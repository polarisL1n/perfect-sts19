"""Optional process limits for reproducing memory-intensive experiments.

On Windows install a hard job commit limit *before* launching child processes.
The job contains only the current script and descendants. This works in the
nested-job case if the host permits nesting. Never proceed silently on error.
For Unix export readers an address-space limit is inherited per process.
Do not impose the Unix address-space limit on Lean compilation with many
memory-mapped dependencies. Those mappings can be much larger than the RSS.

Windows definitions follow Microsoft Learn, Job Objects and the structures
JOBOBJECT_EXTENDED_LIMIT_INFORMATION and JOBOBJECT_BASIC_LIMIT_INFORMATION.
"""
import os
import sys


def install(mib):
    if not isinstance(mib, int) or mib < 64:
        raise ValueError("expected a memory limit of at least 64 MiB")
    cap = mib * (1 << 20)
    if os.name != "nt":
        import resource
        old, hard = resource.getrlimit(resource.RLIMIT_AS)
        for bound in (old, hard):
            if bound != resource.RLIM_INFINITY:
                cap = min(cap, bound)
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        return "address_space_per_process", cap
    import ctypes as ct
    from ctypes.wintypes import DWORD, HANDLE, BOOL

    class Basic(ct.Structure):
        _fields_ = [
            ("process_time", ct.c_longlong), ("job_time", ct.c_longlong),
            ("flags", DWORD), ("ws_min", ct.c_size_t), ("ws_max", ct.c_size_t),
            ("processes", DWORD), ("affinity", ct.c_size_t), ("priority", DWORD),
            ("scheduling", DWORD)]

    class Extended(ct.Structure):
        _fields_ = [
            ("basic", Basic), ("io", ct.c_uint64 * 6),
            ("process_memory", ct.c_size_t), ("job_memory", ct.c_size_t),
            ("process_peak", ct.c_size_t), ("job_peak", ct.c_size_t)]

    api = ct.WinDLL("kernel32", use_last_error=True)

    def function(name, restype, *args):
        fn = getattr(api, name)
        fn.argtypes = list(args)
        fn.restype = restype
        return fn

    make = function("CreateJobObjectW", HANDLE, ct.c_void_p, ct.c_wchar_p)
    configure = function("SetInformationJobObject", BOOL, HANDLE, ct.c_int,
                         ct.POINTER(Extended), DWORD)
    assign = function("AssignProcessToJobObject", BOOL, HANDLE, HANDLE)
    current = function("GetCurrentProcess", HANDLE)
    query = function("QueryInformationJobObject", BOOL, HANDLE, ct.c_int,
                     ct.POINTER(Extended), DWORD, ct.c_void_p)
    job = make(None, None)
    if not job:
        raise ct.WinError(ct.get_last_error())
    limits = Extended()
    info_class = 9  # JobObjectExtendedLimitInformation
    job_memory_flag = 0x200  # JOB_OBJECT_LIMIT_JOB_MEMORY
    limits.basic.flags = job_memory_flag
    limits.job_memory = cap
    if not configure(job, info_class, ct.byref(limits), ct.sizeof(limits)):
        raise ct.WinError(ct.get_last_error())
    if not assign(job, current()):
        raise ct.WinError(ct.get_last_error())
    result = Extended()
    if not query(job, info_class, ct.byref(result), ct.sizeof(result), None):
        raise ct.WinError(ct.get_last_error())
    if not result.basic.flags & job_memory_flag or result.job_memory != cap:
        raise RuntimeError("Windows job memory limit verification failed")
    # Retain the job handle for this process's lifetime.
    return "job_commit", cap


if __name__ == "__main__":
    import subprocess
    if len(sys.argv) < 3:
        raise SystemExit("usage: python scripts/limit.py MiB command [arguments ...]")
    kind, size = install(int(sys.argv[1]))
    print("limit", kind, size, flush=True)
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
    sys.exit(subprocess.call(sys.argv[2:], creationflags=flags))

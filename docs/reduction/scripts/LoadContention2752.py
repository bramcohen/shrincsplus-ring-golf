"""Simultaneous imports for an isolated Linux queue worker, inside lake env.

The --self-test exercises the launcher and summary with short sleeps only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


def emit(event, **data):
    print(json.dumps(dict(event=event, **data), sort_keys=True), flush=True)


def sample(group):
    if group is None:
        return {}
    result = {}
    for name in ('memory.current', 'memory.peak', 'memory.swap.current',
                 'memory.events', 'cpu.stat', 'memory.pressure'):
        path = group / name
        if path.is_file():
            result[name] = path.read_text().strip()
    return result


def wave(directory, command, n, repeat, group):
    # Stage every child before releasing the single EOF barrier.
    gate, release = os.pipe()
    ready, arrived = os.pipe()
    workers = {}
    try:
        for i in range(n):
            logfile = directory / f'child-{repeat}-{n}-{i}.txt'
            pid = os.fork()
            if pid == 0:
                try:
                    os.close(release)
                    os.close(ready)
                    with logfile.open('wb') as stream:
                        os.dup2(stream.fileno(), 1)
                        os.dup2(stream.fileno(), 2)
                        os.write(arrived, b'1')
                        os.close(arrived)
                        os.read(gate, 1)
                        os.close(gate)
                        os.execv(command[0], command)
                except BaseException:
                    os._exit(127)
            workers[pid] = (i, logfile)
        os.close(gate)
        os.close(arrived)
        for _ in range(n):
            if os.read(ready, 1) != b'1':
                raise RuntimeError('child failed at start barrier')
        os.close(ready)
        emit('start', n=n, repeat=repeat, counters=sample(group))
        start = time.monotonic()
        os.close(release)
        durations = []
        errors = []
        cpu = 0.
        records = []
        while workers:
            pid, status, usage = os.wait4(-1, os.WNOHANG)
            if not pid:
                if group is not None:
                    for child in workers:
                        try:
                            stat = Path(f'/proc/{child}/statm').read_text().split()
                        except ProcessLookupError:
                            continue
                        except FileNotFoundError:
                            continue
                        if stat and int(stat[1]) * os.sysconf('SC_PAGE_SIZE') > 9_500_000_000:
                            emit('rss_limit', pid=child, n=n, repeat=repeat)
                            raise RuntimeError('child RSS over 9.5 GB')
                time.sleep(.01)
                continue
            duration = time.monotonic() - start
            i, logfile = workers.pop(pid)
            rc = os.waitstatus_to_exitcode(status)
            if rc:
                errors.append([i, rc, logfile.read_text(errors='replace')[-1200:]])
            durations.append(duration)
            cpu += usage.ru_utime + usage.ru_stime
            records.append(dict(n=n, repeat=repeat, index=i, wall_s=duration,
                                user_s=usage.ru_utime, sys_s=usage.ru_stime,
                                maxrss_native=usage.ru_maxrss, exit=rc,
                                major_faults=usage.ru_majflt, minor_faults=usage.ru_minflt))
        wall = max(durations)
        counters = sample(group)
        for record in records:
            emit('process', **record)
        if errors:
            emit('failed', errors=errors, counters=counters)
            raise RuntimeError('incomplete wave')
        emit('wave', n=n, repeat=repeat, batch_s=wall,
             median_process_s=statistics.median(durations),
             mean_process_s=statistics.mean(durations), cpu_s=cpu,
             loads_per_s=n / wall, counters=counters)
        return wall, durations
    finally:
        for pid in workers:
            try:
                os.kill(pid, 9)
            except ProcessLookupError:
                pass
        for pid in workers:
            os.waitpid(pid, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    group = None
    source = b'import Mathlib\n'
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        if args.self_test:
            command = [shutil.which('sleep'), '0.04']
            emit('synthetic', workload='sleep only')
        else:
            if sys.platform != 'linux' or os.geteuid() == 0:
                raise SystemExit('requires unprivileged Linux guest worker')
            cg = next(line[3:] for line in Path('/proc/self/cgroup').read_text().splitlines()
                      if line.startswith('0::'))
            group = Path('/sys/fs/cgroup') / cg.lstrip('/')
            cpus = sorted(os.sched_getaffinity(0))
            if len(cpus) < 12 or (group / 'memory.max').read_text().strip() != str(24 * 2**30) or (
                    group / 'memory.swap.max').read_text().strip() != '0':
                raise SystemExit('require 12 available CPUs, 24 GiB group cap and zero group swap')
            path = Path('LoadControl2752.lean')
            (directory / path).write_bytes(source)
            lean = shutil.which('lean')
            if not lean or not os.environ.get('LEAN_PATH'):
                raise SystemExit('run inside lake env')
            # Keep the project working directory so relative LEAN_PATH entries resolve.
            command = [lean, '-j1', '-M', '8000', '-R', tmp, str(directory / path)]
            emit('environment', cpus=cpus, kernel=os.uname().release, arch=os.uname().machine,
                 lean=subprocess.check_output([lean, '--version'], text=True).strip(),
                 source_sha256=hashlib.sha256(source).hexdigest(),
                 manifest_sha256=hashlib.sha256(Path('lake-manifest.json').read_bytes()).hexdigest(),
                 cpu_max=(group / 'cpu.max').read_text().strip(), counters=sample(group))
        sizes = (1, 4, 8, 12)
        wave(directory, command, 1, 0, group)
        samples = {n: [] for n in sizes}
        for repeat, order in enumerate((sizes, sizes[::-1], (4, 12, 1, 8)), 1):
            for n in order:
                samples[n].append(wave(directory, command, n, repeat, group))
        base = statistics.median(s[0] for s in samples[1])
        for n in sizes:
            batch = statistics.median(s[0] for s in samples[n])
            times = [t for _, values in samples[n] for t in values]
            emit('summary', n=n, count=len(times), median_batch_s=batch,
                 mean_process_s=statistics.mean(times), median_process_s=statistics.median(times),
                 loads_per_s=n/batch, speedup=n*base/batch, efficiency=base/batch,
                 synthetic=args.self_test)


if __name__ == '__main__':
    main()

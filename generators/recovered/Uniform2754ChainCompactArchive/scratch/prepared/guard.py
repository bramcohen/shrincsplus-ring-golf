import subprocess as sp, os,re,sys,time,pathlib
name='Uniform2754ChainCompactFull'+sys.argv[1]
assert name.startswith('Uniform2754ChainCompactFullPrepared') and name.isalnum()
with open(name+'.test','w') as f:
 p=sp.Popen(['bash','alias29_test.sh',name],env={**os.environ,'LEAN_RSS_LIMIT_KIB':'11534336'},stdout=f,stderr=sp.STDOUT)
 started=None
 while p.poll() is None:
  status=sp.check_output(['ps','-Ao','pid=,rss=,vsz=,args='],text=True)
  for r in re.finditer(r'^\s*(\d+)\s+(\d+)\s+(\d+)\s+\S+/bin/lean -j 1 -o trade2755/'+name+r'\.olean ',status,re.M):
   pid,rss,vsz=map(int,r.groups())
   if not started:started=time.monotonic()
   if vsz>511000000 or rss>11000000 or time.monotonic()-started>150:
    print('Stopping',pid,rss,vsz,flush=True)
    os.kill(pid,15)
    break
  time.sleep(.25)
sys.exit(p.returncode)

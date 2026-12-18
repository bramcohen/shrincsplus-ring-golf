import subprocess,time,pathlib,os
root='Uniform2754ChainLateProof'
a=pathlib.Path(root+'Append.olean')
for j in range(480):
 if a.exists():break
 if 'error:' in a.with_suffix('.lean.log').read_text():raise SystemExit('helper not ready')
 time.sleep(3)
else: raise SystemExit('timeout')
for i in [10,11]:
 name=root+'Computed'+str(i)
 print('Checking',name,flush=True)
 subprocess.run(['bash','alias29_test.sh',name],check=True,env=dict(os.environ,LEAN_RSS_LIMIT_KIB='11534336'))

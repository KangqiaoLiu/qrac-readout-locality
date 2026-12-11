# Exact BFS labels are hints only; SemanticN checks every transition in Lean.
from collections import deque
from pathlib import Path
cols=[3,7,15,31,63,127,255,511,507,1019,2043,2011,2009,4057,3801,3785,7881,6857,6729,6721,4673,4161,4097,1,2,4,8,16,32,64,128,256,512,1024,2048,4096]
d=[None]*8192;d[0]=0;q=deque([0])
while q:
    s=q.popleft()
    for h in cols:
        y=s^h
        if d[y] is None: d[y]=d[s]+1;q.append(y)
assert max(d)==5 and sum(d)==28992
packed=hex(sum(v << (3*i) for i,v in enumerate(d)))
stub=Path('SemanticN.in').read_text()
decls="\n".join(f"private theorem ck{k} : block {k} = true := by decide" for k in range(32))
table="\n".join(f"    · exact ck{k}" for k in range(32))
Path('SemanticN.lean').write_text(stub.replace('@PACKED@',packed).replace('@COLS@',str(cols)).replace('@DECLS@',decls).replace('@TABLE@',table))

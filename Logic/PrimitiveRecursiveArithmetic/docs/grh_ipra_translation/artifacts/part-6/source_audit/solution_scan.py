"""Inspect the pinned analytic source tree lexically; no Lean kernel is invoked."""
from pathlib import Path
import argparse,json,re,subprocess
from collections import Counter

REVISION='d97f9ca4d86369358c8fd71c5f109a245ac1f305'
PREFIX='Analysis/GeneralizedRiemannHypothesis/Lean/grh/'
TREE='0f9babca4f2b2176c9fd0c12eb9b4d7481762d3a'
CHALLENGE='4230ff8fe8b0265a44db348c22cd5f03a7c3f3fe'
COMPARATOR='41af22dfbc5566ecd62268b4fed5548c30a8f529'
TOKENS=re.compile(r'\b(sorry|admit|sorryAx|native_decide|axiom|axioms|constant|opaque|unsafe)\b')
DELIM=re.compile(r'/-|-/|--|"')

def lexical_text(source):
    """Remove ordinary strings and nested comments, retaining other text."""
    j=depth=0
    chunks=[]
    while marker:=DELIM.search(source,j):
        token=marker.group(0)
        if not depth:
            chunks.append(source[j:marker.start()])
        if depth:
            depth+=int(token=='/-')-int(token=='-/')
        elif token=='/-':
            depth=1
            chunks.append(' ')
        elif token=='--':
            j=source.find('\n',marker.end())
            if j<0: return ''.join(chunks)
            continue
        elif token=='"':
            j=marker.end()
            while j<len(source) and source[j]!='"':
                j+=2 if source[j]=='\\' else 1
            j+=1
            chunks.append(' ')
            continue
        j=marker.end()
    if not depth:
        chunks.append(source[j:])
    return ''.join(chunks)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('checkout',type=Path)
    a.add_argument('--revision',default=REVISION,help='commit/ref containing the pinned analytic tree')
    opts=a.parse_args()
    cmd=['git','-C',str(opts.checkout)]
    for path,oid in [('src',TREE),('Challenge.lean',CHALLENGE),('comparator.json',COMPARATOR)]:
        got=subprocess.check_output(cmd+['rev-parse',opts.revision+':'+PREFIX+path],text=True).strip()
        if got!=oid:
            raise ValueError('Source object differs from the audited revision: '+path)
    print('Requested revision: '+opts.revision)
    ls=subprocess.check_output(cmd+['ls-tree','-r',TREE]).decode().splitlines()
    inputs=[]
    for row in ls:
        meta,name=row.split('\t',1)
        if name.endswith('.lean'):inputs.append((meta.split()[2],name))
    n=len(inputs)
    assert n==805
    inputs.extend([(CHALLENGE,'Challenge.lean'),(COMPARATOR,'comparator.json')])
    blob_data=subprocess.check_output(cmd+['cat-file','--batch'],
                            input=('\n'.join(x for x,y in inputs)+'\n').encode())
    offset=0
    solution_tokens=Counter()
    for index,(sha,name) in enumerate(inputs):
        end=blob_data.index(b'\n',offset)
        digest,kind,length=blob_data[offset:end].decode().split()
        assert digest==sha and kind=='blob'
        offset=end+1+int(length)
        source=blob_data[end+1:offset].decode()
        assert blob_data[offset:offset+1]==b'\n'
        offset+=1
        if index<n:
            code=lexical_text(source)
            solution_tokens.update(TOKENS.findall(code))
            assert not re.search(r'^\s*(?:(?:public|private)\s+)?import\s+.*\bChallenge\b',code,re.M)
        elif name=='Challenge.lean':
            assert TOKENS.findall(lexical_text(source))==['sorry']*5
        else:
            config=json.loads(source)
            assert config['solution_module']=='Main' and config['challenge_module']=='Challenge'
            assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    assert not solution_tokens,solution_tokens
    print(f'{n} pinned solution sources, tree {TREE}. No listed lexical tokens or Challenge import.')
    print('Five deliberate sorry occurrences in the separate comparator challenge.')
    print('Comparator configured for Main with the three expected permitted axioms.')
    print('This is a lexical and configuration audit, not a kernel dependency analysis.')

if __name__=='__main__':
    main()

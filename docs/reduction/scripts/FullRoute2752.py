"""Full scope. Use --recount with the Int3 objects locally available."""
import subprocess
import sys

base='1c37db3f2'
tip='b45a02cdd593360eab4f64704d89c2a8643e98b6'
if '--recount' in sys.argv:
    def tree(ref):
        output=subprocess.check_output(['git','ls-tree','-rl',ref,'src'])
        return {name:(meta.split()[2],int(meta.split()[3]))
                for line in output.splitlines() for meta,name in [line.split(b'\t',1)]
                if name.endswith(b'.lean')}
    if '--int3b' in sys.argv:
        base,tip=tip,'f2786807ec88d17be2b73f837870e21066ab5f8c'
    if '--int3c' in sys.argv:
        base='f2786807ec88d17be2b73f837870e21066ab5f8c'
        tip='c1134dff023070464370d47d1f961064766b2de1'
    if '--int3g' in sys.argv:
        base='c1134dff023070464370d47d1f961064766b2de1'
        tip='63f144bd71d6aecc1c735b896fd7d5d33f8e0171'
    if '--int3i' in sys.argv:
        base='63f144bd71d6aecc1c735b896fd7d5d33f8e0171'
        tip='07cc29e1e5e1d7d8eef4ea0a636fadfc868e3cfd'
    a,b=tree(base),tree(tip)
    changed=[f for f in b if b[f]!=a.get(f)]
    print(len(changed),sum(f not in a for f in changed),len(a.keys()-b.keys()),
          sum(a[f][1] for f in changed if f in a),sum(b[f][1] for f in changed))
    sys.exit()

if '--direct' in sys.argv:
    def measure(ref, names, prefix=''):
        paths = ''.join(ref+':src/'+prefix+n+'.lean\n' for n in names.split())
        sizes = subprocess.check_output(['git','cat-file','--batch-check=%(objectsize)'],
                                        input=paths, text=True).splitlines()
        assert len(sizes) == len(names.split())
        return sum(map(int, sizes))
    parts=' '.join(f'Tables{i}P{j}' for i,n in enumerate((3,6,3)) for j in range(1,n+1))
    nr='StepsR8N RootCostV2N RootCostV3N RootCostV4N'
    alias=' '.join(f'{n:02}{suffix}' for n in range(7,29) for suffix in 'BCDEF')
    print('alias',measure('fb47747c8',alias,'Alias29Check'))
    users=' '.join(f'{n:02}I' for n in range(7,29))
    print('checked',measure('1200eba18',alias,'Alias29Check'),
          measure('1200eba18','Alias29CheckedStage'),
          measure('1200eba18',users,'Alias29Check')-measure('fb47747c8',users,'Alias29Check'))
    scan='UseLoop UseEntry JoinOne JoinBatch UseTight JoinTight Fill Next'
    def scan_delta(names):
        return measure('b1219b496',names)-measure('d52a3b2e2',names)
    print('scan',measure('b1219b496',scan,'Top2752Scan'),scan_delta('Top2752ScanRoot'),
          measure('b1219b496','SignLogHT3HeapFirst2752'),scan_delta('SignLogHT3HeapJoin2752'),
          scan_delta(' '.join('SignLogCapMeter'+n+'2752' for n in 'Fill First Loop Next State Walk'.split())))
    def inc(names):
        return measure('8c645b4c8',names)-measure('3afcb8f59',names)
    print('pair',measure('3afcb8f59','LoopB LoopW LoopEntry','Top2752Scan'),
          measure('8c645b4c8','Tip Pair AnyMode PairWide UseTurn','Top2752Scan'),
          inc('Top2752ScanPairIdx'),inc('Top2752ScanUseOne'),
          inc('SignLogCapMeterLoop2752 SignLogCapMeterNext2752'))
    def import_delta(base, tip):
        changed = subprocess.check_output(
            ['git','diff','--name-only',base,tip,'--','src'], text=True)
        names = ' '.join(x[4:-5] for x in changed.splitlines())
        return measure(tip,names)-measure(base,names)
    print('interior imports',import_delta('03d41de2c','5ea7ad0ca'),
          import_delta('46a9729c4','a53fbf79a'))
    print('fold and history',import_delta('55ad2c65f','6a2082ae9'),
          import_delta('3be20c474','f44fbb977'),import_delta('07cc29e1e','a733f50da'))
    print('offset and residual',import_delta('a733f50da','3b89e1a3e'),
          import_delta('3b89e1a3e','f31bae9eb'))
    print('tree inputs',*(measure('3f658e1ac',n) for n in ('Alias29TreeInputs','Alias29TreeLeafModel')))
    print('tree clients',*(measure('3f658e1ac',n)-measure(base,n) for base,n in [
        ('6a2082ae9','Alias29SrSpec Alias29JointDefinitions'),
        ('952daf053','Alias29SrLeafValues'),('6a2082ae9','Alias29TreeFold')]))
    print('fold header',*(measure('2a67063e7',n)-measure('3f658e1ac',n)
          for n in ('Alias29TreeFold','Alias29TreeDouble','Top2752Leaves')))
    print('tree terms',measure('0f8c9c2ba','Alias29TreeTerms'),
          *(measure('0f8c9c2ba',n)-measure('2a67063e7',n)
            for n in 'Alias29SrShared Alias29TreeFold Alias29SrLeafValues Alias29JointDefinitions Top2752Leaves'.split()))
    print('tree groups',*(measure('b09e0797a',n) for n in ('Alias29TreeDigits','Alias29TreeGroups')),
          *(measure('b09e0797a',n)-measure('0f8c9c2ba',n)
            for n in 'Alias29TreeTerms Alias29TreeHash LeafValues2752 Uniform2754ImagesBias'.split()))
    print('readouts',*(measure(ref,'Uniform2752ColumnsTBoundsCells')
                       for ref in ('07cc29e1e','b3f5c657f')))
    print('polynomial inputs',*(measure('0204acfda',n) for n in ('Alias29TreeMul','Alias29TreePolyInputs')),
          *(measure('0204acfda',n)-measure('b09e0797a',n)
            for n in ('Alias29TreeDigits','SignHalfUpper2752')))
    print('histogram',*(measure(ref,'Uniform2752FinalPGuardHistReplay')
                       for ref in ('07cc29e1e','dc89429af')))
    print('tiles and seeds',measure('a3a956713','Alias29PinWeightData'),
          measure('7377c550e','Uniform2754SmallSeed'),
          measure('0829321d1',' '.join('Uniform2754SmallBuilt'+str(i) for i in range(6))),
          measure('0829321d1','ShrinkSmallPlane2752')-measure('7377c550e','ShrinkSmallPlane2752'))
    print('timed path',measure('743f1e0e2','DivideFacts'),measure('743f1e0e2','ExtractFacts'),
          *(measure('743f1e0e2',n)-measure('2be852bc6',n)
            for n in ('VerifierDivideLoop','VerifierExtractSteps','VerifierExtractWindow')))
    print('walk',measure('9526854db','SourceWalkGrid2752'))
    print('frontier',*(measure('21c252e51',name)-measure('8c645b4c8',name)
          for name in ('SignGiveUpCover2752','Top2752ScanPackets')))
    print('narrow',measure('58be7ded5',nr,'Uniform2752FinalPProduct')-
          measure('870cf656d',nr,'Uniform2752FinalPProduct'))
    print('outside',measure('3ccb87e8f','InteriorPacked DepleteWholeTable OverlapUnits',
                            'Uniform2754OutsideTriple'))
    stages=' '.join(f'{n}Stage{j}{w}' for n in range(15,22) for j in range(1,9)
                    for w in (['LL','LR','RL','RR'] if j==1 and n in (15,21) else ['']))
    print('archive',measure('5ea7ad0ca','SignLogRetainedResume2752'))
    repairs='SourceBlockDigit2752 SourceFixedPowers2752 SourceSleepIndex2752 SourceTicketSupport2752 SourceWalkExact2752'
    print('repairs',measure('e1a7cf9c0',repairs)-measure('9526854db',repairs))
    print('stages',measure('bdf7700cb',stages,'Uniform2754Load'))
    print('sections',measure('cab824e21','Alias29Sections'))
    print('payload',measure('e8da4100f','SignImage2752 SignerPayloadBlocks2752'))
    print('front',measure('b33990c64','ShortData SetReplay '+' '.join('SetsData'+str(i)
        for i in range(6)),'Uniform2752InteriorBandSieve'))
    print('hot',measure('c321d5cdb','Alias29Blocks'))
    print('probes',measure('69b36a4d8','ProbeSeries DepleteTable ExceptionTable FutureTable',
                            'Uniform2754OutsideTriple'))
    print('dated',measure('dd3892580','Uniform2752RetainedDated'))
    print('delta',measure('dd3892580','RetainedArithmetic RetainedDonor RetainedRankPacking RankFlag LawRebuild DonorScale RetainedFeeWord','Uniform2752'),measure('dd3892580','Uniform2752RetainedConcrete'))
    print('rolling',measure('3be20c474','Book SparseBook Archive','Uniform2754HighSourceEncoded'))
    print('diff',measure('02751b106','SearchDiffProposal2752 '+' '.join('Alias29Diff'+str(i) for i in range(8))))
    print('low',measure('93328f60f',parts+' TripleReplay','Uniform2752Low'))
    print('words',measure('55ad2c65f','Alias29JointCarry Alias29JointDefinitions Alias29ColumnFamilyTopWire Uniform2752FinalPExtMeterRates VerifierLayerWire'))
    print('leaves',measure('952daf053','Alias29SrLeafValues Alias29SrStable'))
    print('endpoint',measure('c72dedcbb','Uniform2752ReaderFixedLog'))
    print('meter',measure('66f1406e6','BaseB Bound','Uniform2752FinalPExtMeter'))
    print('frame',measure('81f3f7972','Uniform2754CallsFrameModes Uniform2754CallsTapeTypes Uniform2752DigestStep Uniform2754ImagesTapes'))
    print('outside',measure('792c8ac4f','Uniform2754FinalOutside21 Uniform2754ChainRimLedger Uniform2754OutsideTripleBalance'))
    print('trio',measure('9f2138d9b','LatestWide FaceWide ModelFinish Extensions ExtensionSplit TwinJoint'))
    print('nonce',measure('144905187','PoolScope TopStep ReturnChoice ReturnPack ReturnRelation Allowance ReaderInputs','Uniform2752Nonce'))
    print('reader',measure('cca222e11','ReaderResidual2752 ReaderPopSuppliers2752'))
    print('tickets',measure('5e33aa9c9','OrderedTickets Suffix','Uniform2752Interior'))
    sys.exit()

gate=2**25
before=74664543-13554137-2955022
assert before==58155384
rows=[
    ('Front',6845476,963836+25662,1134493),
    ('Chain',5436413,1475156,1475156),
    ('Product',5515114,2031433-61971-124983+26733-74512+2325-31996+9274,1711840),
    ('Retained',3637490,253097,1294379),
    ('Interior',1583554,1583554-215376+65286-576341+1809+10436+15857+13537-98669+42438+3499+1114+3444+1442+1440+1191+4896,666321),
    ('First',1874430,1874430-138888+45527+2268+913-34099-34097-29661+18962-33499+383,1017303),
    ('History',1613817,1613817-28238+5172+3396-34023-55353+347+2140,952501),
    ('Gap',848793,848793-401259+140513+2652+955-7093+1,597820),
    ('Replay',695072,695072-513729+213624,490830),
    ('OtherFTS',6562741,6562741-157928+1791+1732+2325+6821-154995+111055-93268+26069-62537-5023-36979+8735-162445+63362-22164+6632-52981+458-31438+21512-15671+1996-24655+5780-12505+2151+179-62717-2864+3295,6562741),
    ('Shared',0,9092+10708+26403+8762+6782+8*26403,272971),
]
for name,n in [('Tree',3955236),('Programs',11176301),('Reduction',7299387),
               ('Support',950431),('Assembly',161129)]:
    change={'Tree':3218-30973-1968165+83934-sum([26621,53649,28503,58235,20115,21214,21989,62320])+46164-90269+34814+8-38155+18729-53631+23110+2402+34-17613+118-3214+24-26-10409,
            'Programs':-6684-159036+18741-128851+4056-85076+36908-102481+68504-47091+6350-26997+12236-4706+1496+2355+52-33119-4830+49-41834+783-15827+281-3205+24-469-84910+695+7-23529-2+3+6-27363+6998+13057+6+966,
            'Support':-19442-42192-200195+86353+901+704-21105+1-4441+117-53537+1143+1-37445+1831-3-4703-2+684-40140+819+2611+4-27629+2870+2965+6,
            'Reduction':-209880+35569-113270+15159-127728-37898-35522+205-5580+7483+2471+6528-5297-6079-3674+9965-74170+13584-70646+4063-79568+30773-34857+63506-117419+26382-37806-33256-41371+509+2-64346+903}
    rows.append((name,n,n+change.get(name,0),n))
for row in rows:
    print(*row)
totals=[sum(r[i] for r in rows) for i in range(1,4)]
print('total',*totals)
print('over',*(t-gate for t in totals))
print('stages5to9',totals[1]-sum(r[2]-r[3] for r in rows[4:9])-gate)
assert totals[0]==before and totals[2]==gate+6164407

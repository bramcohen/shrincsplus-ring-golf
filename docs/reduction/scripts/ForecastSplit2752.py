"""Reprice selected whole-file purchases against an optional frozen build manifest."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv
import re
import subprocess
import sys

# Role, pinned git object and source module names. See ForecastSplit2752 for branches.
groups = [
    ('Programs', 'b1219b496214cfbede378656291bdf62bd51d78e',
     'SignLogHT3HeapFirst2752'.split()),
    ('Programs', '3f658e1acb350af5eea2e280e053f68d735b6027',
     'Alias29TreeInputs'.split()),
    ('Programs', '743f1e0e2346ca92138888b04fa625ec95e4347c',
     'DivideFacts'.split()),
    ('Programs', '743f1e0e2346ca92138888b04fa625ec95e4347c',
     'ExtractFacts'.split()),
    ('Programs', '5ea7ad0ca15b76fd626dca1ace7bca81cfa52fe9',
     'SignLogRetainedResume2752'.split()),
    ('Programs', 'cab824e214c73d372b0f9da4c0ba050e9c8e3bbe',
     'Alias29Sections'.split()),
    ('Programs', 'c321d5cdb7ee1a2a529b8e4f6fbcc695d87fe8c7',
     'Alias29Blocks'.split()),
    ('Programs', '55ad2c65fdd010e3497714cc3d84e7b3f689b6b7',
     'Alias29JointCarry Alias29JointDefinitions Alias29ColumnFamilyTopWire Uniform2752FinalPExtMeterRates VerifierLayerWire'.split()),
    ('Programs', '952daf0533cd535c2704d3157b9dc372cc23754d',
     'Alias29SrLeafValues Alias29SrStable'.split()),
    ('Support', '1200eba18977c7e3f72ac4a817d3892d3328357a',
     [f'Alias29Check{i:02}{c}' for i in range(7,29) for c in 'BCDEF']),
    ('Support', '1200eba18977c7e3f72ac4a817d3892d3328357a',
     'Alias29CheckedStage'.split()),
    ('Support', '3f658e1acb350af5eea2e280e053f68d735b6027',
     'Alias29TreeLeafModel'.split()),
    ('Support', '0f8c9c2baf8813dd435af6c1b4c6f6336b40f6f3',
     'Alias29TreeTerms'.split()),
    ('Support', 'b09e0797a6e7167e4baa4e5f29315b576abe591b',
     'Alias29TreeDigits'.split()),
    ('Support', 'b09e0797a6e7167e4baa4e5f29315b576abe591b',
     'Alias29TreeGroups'.split()),
    ('Support', '0204acfda617aa6abdcc9b37e1767c4a567a9c30',
     'Alias29TreeMul'.split()),
    ('Support', '0204acfda617aa6abdcc9b37e1767c4a567a9c30',
     'Alias29TreePolyInputs'.split()),
    ('OtherFTS', 'b3f5c657f6d7998d08b6a899ca464ca01ecc22bd',
     'Uniform2752ColumnsTBoundsCells'.split()),
    ('OtherFTS', 'a3a95671343eb85470bb92f1d2fc799eff913445',
     'Alias29PinWeightData'.split()),
    ('OtherFTS', '7377c550e442085dd604a4cfdfef4ececb68bfc5',
     'Uniform2754SmallSeed'.split()),
    ('OtherFTS', '0829321d1b37757d7c2c110fa752afdb187616bc',
     'Uniform2754SmallBuilt0 Uniform2754SmallBuilt1 Uniform2754SmallBuilt2 Uniform2754SmallBuilt3 Uniform2754SmallBuilt4 Uniform2754SmallBuilt5'.split()),
    ('OtherFTS', '9526854db9855814bee8ae6d3aa38565e5559a64',
     'SourceWalkGrid2752'.split()),
    ('OtherFTS', '3ccb87e8f10a5ed2f8fea61759e2eda1b8bd7c2c',
     'Uniform2754OutsideTripleInteriorPacked Uniform2754OutsideTripleDepleteWholeTable Uniform2754OutsideTripleOverlapUnits'.split()),
    ('OtherFTS', 'bdf7700cb20dbe322ef16990f332926fbfc22cb2',
     ['Uniform2754Load'+str(i)+'Stage'+str(j)+s for i in range(15,22) for j in range(1,9) for s in (['LL','LR','RL','RR'] if j==1 and i in (15,21) else [''])]),
    ('OtherFTS', '69b36a4d8aaec73d610c2f63017018114e770359',
     'Uniform2754OutsideTripleProbeSeries Uniform2754OutsideTripleDepleteTable Uniform2754OutsideTripleExceptionTable Uniform2754OutsideTripleFutureTable'.split()),
    ('OtherFTS', 'dd3892580f1720c71538576107b48598f60d85f6',
     'Uniform2752RetainedDated'.split()),
    ('OtherFTS', 'dd3892580f1720c71538576107b48598f60d85f6',
     'Uniform2752RetainedConcrete'.split()),
    ('OtherFTS', '792c8ac4f4e118048025e7707034dd41567d66e6',
     'Uniform2754FinalOutside21 Uniform2754ChainRimLedger Uniform2754OutsideTripleBalance'.split()),
    ('Product', 'dc89429af9732dd09f3a17ed611399e94a25139d',
     'Uniform2752FinalPGuardHistReplay'.split()),
    ('Tree', 'b1219b496214cfbede378656291bdf62bd51d78e',
     'Top2752ScanUseLoop Top2752ScanUseEntry Top2752ScanJoinOne Top2752ScanJoinBatch Top2752ScanUseTight Top2752ScanJoinTight Top2752ScanFill Top2752ScanNext'.split()),
    ('Tree', '8c645b4c828caf699e71ec92737c038a28be681c',
     'Top2752ScanTip Top2752ScanPair Top2752ScanAnyMode Top2752ScanPairWide Top2752ScanUseTurn'.split()),
    ('Tree', '02751b1064303a415530c66d292572027d751613',
     'SearchDiffProposal2752 Alias29Diff0 Alias29Diff1 Alias29Diff2 Alias29Diff3 Alias29Diff4 Alias29Diff5 Alias29Diff6 Alias29Diff7'.split()),
    ('Tree', '93328f60f4733ba5ebf99058820a1bad95ffc712',
     'Uniform2752LowTables0P1 Uniform2752LowTables0P2 Uniform2752LowTables0P3 Uniform2752LowTables1P1 Uniform2752LowTables1P2 Uniform2752LowTables1P3 Uniform2752LowTables1P4 Uniform2752LowTables1P5 Uniform2752LowTables1P6 Uniform2752LowTables2P1 Uniform2752LowTables2P2 Uniform2752LowTables2P3 Uniform2752LowTripleReplay'.split()),
    ('Front', 'b33990c64e216c656b7f5723dc8fcd885ffc5d21',
     'Uniform2752InteriorBandSieveShortData Uniform2752InteriorBandSieveSetReplay Uniform2752InteriorBandSieveSetsData0 Uniform2752InteriorBandSieveSetsData1 Uniform2752InteriorBandSieveSetsData2 Uniform2752InteriorBandSieveSetsData3 Uniform2752InteriorBandSieveSetsData4 Uniform2752InteriorBandSieveSetsData5'.split()),
    ('Retained', 'dd3892580f1720c71538576107b48598f60d85f6',
     'Uniform2752RetainedArithmetic Uniform2752RetainedDonor Uniform2752RetainedRankPacking Uniform2752RankFlag Uniform2752LawRebuild Uniform2752DonorScale Uniform2752RetainedFeeWord'.split()),
    ('First', '3be20c4744a14bc12ab007fdffed334d5a579dde',
     'Uniform2754HighSourceEncodedBook Uniform2754HighSourceEncodedSparseBook Uniform2754HighSourceEncodedArchive'.split()),
    ('Reduction', '66f1406e6672e7f755e6e2665ae40d636c9e872c',
     'Uniform2752FinalPExtMeterBaseB Uniform2752FinalPExtMeterBound'.split()),
    ('Reduction', '81f3f79727e57e5d89ef3f32390b0bdd97b2fb60',
     'Uniform2754CallsFrameModes Uniform2754CallsTapeTypes Uniform2752DigestStep Uniform2754ImagesTapes'.split()),
    ('Reduction', '9f2138d9bb71a11fe70a17e147a1db92953844cd',
     'LatestWide FaceWide ModelFinish Extensions ExtensionSplit TwinJoint'.split()),
    ('Reduction', '14490518758ebf2a1810b076ff27c04bf9d2da9a',
     'Uniform2752NoncePoolScope Uniform2752NonceTopStep Uniform2752NonceReturnChoice Uniform2752NonceReturnPack Uniform2752NonceReturnRelation Uniform2752NonceAllowance Uniform2752NonceReaderInputs'.split()),
    ('Reduction', 'cca222e11e1a55a0d2e85a78080825726aefd9e3',
     'ReaderResidual2752 ReaderPopSuppliers2752'.split()),
    ('Reduction', '676b41292324ba40caffa28c187f90a9140ccb41',
     'SearchProposal2752 Uniform2754V4 Uniform2754V5 Uniform2754V6'.split()),
    ('Reduction', '32b94b58fcbc4168abad483ce36fe5f73d352826',
     'PairBatch0 PairBatch1 PairBatch2 PairBatch3 PairBatch4 PairBatch5 PairBatchFast'.split()),
    ('Reduction', '33e3db33f5c7796ab4089e80b4641975f18ccca8',
     'MorePairs'.split()),
    ('First', '7f08d4bf5fca1f97dc040cde46b1db6c30fe39a6',
     'Uniform2754HighSourceRollingCarrierInverse'.split()),
    ('Gap', '96a650fc4e8526ebcbafd6b44aff652bb633392e',
     'IncompletePacked2752 Uniform2754IncompleteD1RankCacheData0 Uniform2754IncompleteD1RankCacheData1 Uniform2754IncompleteD1RankCacheData2 Uniform2754IncompleteD1RankData0 Uniform2754IncompleteD1RankData1 Uniform2754IncompleteD1RankData2 Uniform2754IncompleteD1RankPriceData0 Uniform2754IncompleteD1RankPriceData1 Uniform2754IncompleteD1RankPriceData2'.split()),
    ('Gap', '434ccedfe6912bbf4cf517fe005400a89b1d93f1',
     'Uniform2752CutInverse'.split()),
    ('Gap', 'a9d7c0ed663f9f9421997f538a55a6b5e3ae7aeb',
     'Uniform2754LateBudget'.split()),
    ('History', '25db2a550b42fb334b072699597ea1645ff6a671',
     'Uniform2754OutsideTripleEdgeTable'.split()),
    ('History', '9a90e5fb3fa0d34c58315726a5f0a3f93d75f79c',
     'Uniform2752HistoryFibres'.split()),
    ('Reduction', 'e865aa37080ce30e13541b767b67e7280953f544',
     'ReaderGateOff2752 ReaderGridP2752 ReaderPlace2752'.split()),
    ('Tree', 'e28834a6e4f5cbb293758734d94ffb85f0ef34cb',
     'Uniform2752FinalPTops2752'.split()),
    ('Front', '0572f3b2e835abb43dbb344abb4bb716e61658bc',
     'Uniform2752FrontBuckets Uniform2752FrontMask Uniform2752FrontMenu Uniform2752FrontPrefix Uniform2752FrontReach Uniform2752FrontRoute Uniform2752FrontSlice Uniform2752FrontSplit Uniform2752FrontStream Uniform2752FrontTotal'.split()),
    ('Front', '41b772b9615ef181b210eb23407913d048ea7134',
     'Uniform2752FrontSelect'.split()),
    ('Product', '2e6db970ae8bcf6e0304e33b86be87096e2a0289',
     'Uniform2752ProductBanks Uniform2752ProductBasis Uniform2752ProductBorrow Uniform2752ProductEdges Uniform2752ProductEntry Uniform2752ProductFold Uniform2752ProductItems Uniform2752ProductLeast Uniform2752ProductNative Uniform2752ProductPacked Uniform2752ProductPadding Uniform2752ProductPhysical Uniform2752ProductProposal Uniform2752ProductQuick Uniform2752ProductRankPaid Uniform2752ProductReadout Uniform2752ProductScalarFold Uniform2752ProductSegmentPilot Uniform2752ProductSegments Uniform2752ProductSparse Uniform2752ProductSupport Uniform2752ProductTail Uniform2752FinalPProductEBankDefs Uniform2752FinalPProductRankCertDefs Uniform2752FinalPProductRankSlicesAll'.split()),
    ('Product', '2e6db970ae8bcf6e0304e33b86be87096e2a0289',
     ['Uniform2752FinalPProductRankCertK_0_0'] +
     [f'Uniform2752FinalPProductRankCertK_{a}_{m}' for a in (1,2,4,5) for m in range(5)] +
     [f'Uniform2752FinalPProductRankCertK_{a}_{m}_F{j}'
      for a,n in ((1,1),(2,1),(4,8),(5,5)) for m in range(1,5) for j in range(n)]),
    ('First', '0f0858b95d3a9175b81cec3fddc1c2b2c979a03a',
     ['Uniform2752LargeFirstBook'+str(i) for i in range(29,46)]),
    ('Interior', '0f0858b95d3a9175b81cec3fddc1c2b2c979a03a',
     ['Uniform2752InteriorFoldBook'+str(i) for i in range(4,29)]),
    ('First', '0f0858b95d3a9175b81cec3fddc1c2b2c979a03a',
     'Uniform2752FirstBookStream'.split()),
    ('Front', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     ['AggregateReplay2752','BinDifferences2752','ImageStreamCodec2752','MinimalReplay2752'] + ['Uniform2752InteriorBandSieve'+t+str(i) for t,n in [('AggData',7),('MinimalTable',7),('BinsData',34)] for i in range(n)]),
    ('Programs', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     'Alias29Images ImageStreamChunks2752 ImageStreamFields2752 SignImage2752 SignerPayloadBlocks2752'.split()),
    ('Reduction', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     'Alias29Alphabet Alias29HeaderTickets AlphabetRuns2752'.split()),
    ('Interior', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     'Uniform2752InteriorBandTransportCheck Uniform2752InteriorBandTransportCheckG'.split()),
    ('Replay', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     ['Alias29CachedRows','CacheSlices2752','CacheSliceSource2752','CacheSliceWeights2752'] + ['CacheSliceTab'+str(i) for i in range(0,978,24)]),
    ('OtherFTS', 'd94caa134b9a7f21655a08c8834d8e1a28516bed',
     'WarmPolicyData2752'.split()),
    ('Interior', '13f413ef6ba12dc49dc24db38ebb663e63512f39',
     'Uniform2752InteriorGrants Uniform2752InteriorMembers Uniform2752InteriorProposal Uniform2752InteriorQuotas Uniform2752InteriorScaled Uniform2752InteriorShareWord Uniform2752InteriorShares'.split()),
    ('Interior', '5e33aa9c99b759db374ee50c99fd5a4bdec10d24',
     'Uniform2752InteriorDrawRate Uniform2752InteriorFrontQuote Uniform2752InteriorMenuTrace Uniform2752InteriorOrderedPool Uniform2752InteriorOrderedTickets Uniform2752InteriorSuffix Uniform2752InteriorSuffixFlag Uniform2752InteriorSuffixBlock Uniform2752InteriorCutRead'.split()),
    ('Interior', 'd3a9074ff24a7c18273be6a73088ffb06c001b21',
     'Uniform2752InteriorBandLinearRow Uniform2752InteriorPlainPrefix Uniform2752InteriorShiftRows'.split()),
    ('Interior', '15c95e212c6b16f506005b8744b9f34b5c237afc',
     'Uniform2752InteriorFrozenQuote'.split()),
]

def sources(rev, names):
    data = subprocess.check_output(['git','cat-file','--batch'],
        input=''.join(f'{rev}:src/{name}.lean\n' for name in names).encode())
    for name in names:
        header, data = data.split(b'\n',1)
        assert header.split()[1]==b'blob', (name,header)
        n=int(header.split()[-1])
        block,data=data[:n],data[n+1:]
        yield name,n,sha256(block).hexdigest()
    assert not data

def category(name, role, front):
    if role!='count':
        return dict(machine='Programs',tree='Tree',assembly='Assembly',
                    reduction='Reduction',support='Support')[role]
    if name in front:
        return 'Front'
    if name in {'Uniform2752RetainedArithmetic','Uniform2752RetainedDonor',
                'Uniform2752RetainedRankPacking'}:
        return 'Retained'
    if name.startswith(('Alias29Eval','Alias29CachedRows')):
        return 'Replay'
    family=''.join(re.findall('[A-Z][a-z]*|[0-9]+',re.sub('^(Uniform275[24]|Alias29)','',name))[:2])
    if family.startswith('Chain'):
        return 'Chain'
    if family.startswith('FinalP') or family=='ProductScalar':
        return 'Product'
    return {'RetainedSelection':'Front','InteriorBand':'Interior','InteriorFold':'Interior',
            'LargeFirst':'First','HighSource':'First','OrdinaryHistory':'History',
            'OutsideTriple':'History','IncompleteD':'Gap','LatePrefix':'Gap',
            'PairedHigh':'Replay','PairedLow':'Replay'}.get(family,'OtherFTS')

def compare(manifest, scope, roles, issued, direct):
    # Use the same optional historical input convention as SlicePrice2752.
    from contextlib import redirect_stdout
    from io import StringIO
    import runpy
    sys.argv=[str(issued),str(scope),str(roles)]
    with redirect_stdout(StringIO()):
        old=runpy.run_path(str(issued))
    assert len(old['before'])==13954
    front={r.split()[0] for r in (scope/'front.tsv').read_text().splitlines()}
    frozen, same, common, cap = Counter(), Counter(), Counter(), Counter()
    exact=price=raw=0
    for n in sorted(old['before']):
        role=category(n,old['role'][n],front)
        data=(scope/'hand-src'/(n+'.lean')).read_bytes()
        assert len(data)!=old['cost'][n]
        if n not in direct:
            frozen[role]+=len(data)
        if n in manifest:
            z,h=manifest[n]
            if n not in direct:
                common[role]+=z
            if sha256(data).hexdigest()==h:
                exact+=1
                price+=old['cost'][n]
                raw+=len(data)
                if n not in direct:
                    same[role]+=z
        if n.startswith('Uniform2754Rim'):
            cap['count']+=1
            cap['written']+=len(data)
            cap['price']+=old['cost'][n]
    print('overlap',exact,raw,price)
    print('Rim',dict(cap))
    for k in budgets:
        print('raw comparison',k,frozen[k],common[k],same[k])

report=subprocess.check_output([sys.executable,'-I','-B',str(Path(__file__).with_name('RouteTen2752.py'))],text=True)
budgets={r.split()[1]:int(r.split()[3]) for r in report.splitlines()[:16]}
manifest={}
if len(sys.argv)>1:
    members=Path(sys.argv[1])
    assert sha256(members.read_bytes()).hexdigest()=='9f4811ce12a27fec0960cf9b7438abf38d46c80b6d8ff7c4760aa922a7877233'
    with members.open() as stream:
        manifest={r['module']:(int(r['bytes']),r['sha256']) for r in csv.DictReader(stream,delimiter='\t') if r['origin']!='nested'}
    assert len(manifest)==9194 and sum(z for z,h in manifest.values())==408765287
seen=set()
a,b=Counter(),Counter()
for role,rev,names in groups:
    money=0
    for n,z,h in sources(rev,names):
        assert n not in seen,n
        seen.add(n)
        money+=z
        if manifest.get(n)==(z,h):
            a[role]+=z
        else:
            b[role]+=z
    print('purchase',role,rev,len(names),money)
print('purchased',len(seen),sum(a.values())+sum(b.values()))
if manifest:
    for k in budgets:
        c=budgets[k]-a[k]-b[k]
        assert c>=0
        print('split',k,a[k],b[k],c)
    print('total',sum(a.values()),sum(b.values()),sum(budgets.values())-sum(a.values())-sum(b.values()))
    if len(sys.argv)>2:
        compare(manifest,*map(Path,sys.argv[2:]),seen)

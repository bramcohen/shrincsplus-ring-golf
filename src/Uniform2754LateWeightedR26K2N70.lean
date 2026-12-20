import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,26⟩
def factors := Factors.ofNum 4257 5089 4409

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33fa7f03529ad800d33fa7f03529ad80000000000000000000d53fa7f03529ad800d53fa7f03529ad80000000000000000000d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨43,65538,0xd5d6aa1a2a512ae000000000000000000000000000000000000d732de47d1a2a17000000000000000000000000000000000000d76751cbccb45ec00d911a6440ad5b3300d509eb40951e99900d96d45770bdf45000d563192d5b042ae00d9e71d5408a61f800d5d72bd007874e100db440ec98e11d1700d734811f674075900dba7b5b558abd3800d77371ccf8cdeef00dbc8382e3ee134500d31b2398e3910b6000000000000000000000000000000000000d71f6812389baf0000000000000000000000000000000000000d77686e2c1b615c000000000000000000000000000000000000d7b5510a9f2e9fb00d572eea567e020e00d544f411791b47300d5ef14fd35830d300d5b1d49144bfa0000d749f901c35b8c700d71fb8a63aaf38900d7b673f5d3e6f5e00d7788f44bb097d000d91cc4daa32c98e00d7c4618e140922500d91f6162968da3400d32e78ccd1f3253⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨130,65538,0xd79ed46ab8ae15d00d756262bc9f10c500d7c3ffdd305319100d771f47dec1d5ba00d7da1cc27cf52f400d7793afde33e96e00d7cf0fb83c2498100d757cb67c810c7f00d770f964d404e6e00d587c2eacb00e6900d3ab600e403064200cfdaa2b39377b3a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨418,68774,0xd5fd42f0a22614a00d701f7c962c5eb900d70428e09ea83ce00d53c09cce6f85a000d554587af0873ed00d56232140bef4a700cfb2d4c6709cede00d1b8db1f68fa7db00d3191071717e9c200db8c414719c4fd400d75b32e8300757700db6fec8cbb9920300d73db109a9d308800db3e96022f8955500d705a725115bd9700d9ec6bae9bcd58700d56afbfcda47d3400d925424e41892b800d33e2c9373b6b6c00d3c7cd04c073ed100c9e3ecaa74c6b1200d5f990a67b8410700d7001ea44f74e9700d7024fbb8b573ad00d53934467e5265500d55182f487e149f00d55f5c8da34955b00cfa544ef07fe15a00d1b21333b4ab11800d315ac7b9756e6300d912637372c352d00d758e52d7a6152300d7fefeebe0b757d00d73b8e1706218ee00d7bb9f49529e7a800d703cdfffe0ad7500d7580d0303de66c00d568267671a1de700d599e874ed82ec800d33ac89d998f00900d12661028e623bb00c9c4ab0b6c9b066⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨642,75783,0xd504c45bd4b9ad200d5085904f8f4fe70000000000000000000d31a1f442d8871700d32ee5e46be62850000000000000000000cd4216885c0894000cf2b84d5250cc1000db09cc7964df1ac00d5c220ad63fc42800d9bda15ec63b4ce00d571fa85663db6000d95708bd1cee22100d50ad0b020e7ed600d7cfee5cb6744fb00d33c86ed827fa2200d5cda26dc47009400cf997c6a84830a600cf43ebd45c0fca600c726b4fb43da0a30000000000000000000d5006d3b145cb6500d503fc6bb7844730000000000000000000d313e18c1ffd06b00d3288b172907a060000000000000000000cd277aa911dd87a00cf1d2b8cc8ee7fa00d77289fb4db67c000d5bbce1a31689cc00d737c2b3df6c70100d56c87a3973159600d5e14b104912e1900d506705cb801b3300d546cbeadce385600d33619abc94d78300d345ee8d68116cb00cf8a7f83dee0c6400cbb91acc680057d00c5d4171f007b301⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨497,80902,0xd1bf84d7109650c000000000000000000000000000000000000cfb834818b9cdd4000000000000000000000000000000000000cb12fe56d704b2500d9124302941719800d3c5764c9e38af500d7ad3c50ee42dc400d35a6c74ac0abc100d72fcafcd38aca600d1c50cb6f36dc2d00d571dc3391a08d900cfd5793df9903f400d33b4adf25bea8500cbcd96f785a718000cb91d77cdcfe7b900c332499d789b0e0000000000000000000000000000000000000d1b1bcaaac52271000000000000000000000000000000000000cfa5892e19cf626000000000000000000000000000000000000c9e1189f90f1a8100d5800b78eb8be7800d3ba93bee9c4ae500d52dd5cf511970500d3515ffb8494d2200d3aca3ec5d90f7600d1b730dcc4b1ef800d3064e0854ac4ad00cfc267c140df08000cfc152ea2c6cf1000cba7753fbbd86a200c914672e4cb366000c1df311538f848c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨405,85098,0xd34d250cc45d9b200d171f54233f014e00d1f0b8fd2cfdc6a00d1097b07def84d800d149788e0414a3900cf3cbd6d05b4cb200cf70aa9f8b2a27d00cd1c6028aad5b2500cd129a91e22569100c78490aaafeacb000c54769f1ee3e47b00bdad3cb1ebff9cc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨276,88847,0xcb81c3ceacdefe000cb8cf919d49089a00cb9455922346c4600c904ba7411e0fd300c92cf0d9287cefd00c943da743b56e3e8ac14e2e9cd2bace400c3782b757d7504c00c3f073ed649cd9200d35534689c6295d00cf0fd17049fa6ff00d1e0935754c861d00cd71ee5e83eb54400d127d36a7d378ea00cb9959729663bb400cf2a05ffba14c2400c952648e9ee8b3100cb76daf24fc91f400c51d08964d4330200c376683ca0de97700bb46e74562722e600cb82b81397ce58e00cb8ded5ebf7fe4900cb9549d70e361f400c905a302c6f838d00c92dd967dd942b700c944c302f06e1fa8ac153fdb4cfb36c000c37a1a8cdc8e07c00c3f26304c3b5dc200d1b20af3de2906100cf10646504960ba00d1337a4868a6fd400cd72b8c7f88cd2700cf7c6c8264f2a3600cb9a4db7815316300cd82f3449cb1e5b00c9534d1d53ffeec00c9f0ce9336c288e00c51e0021fccfb1b00c1ebdf80907611f00bb4a0978d1735cf⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨384,91543,0xc7e6c26eb296cd900c7f3f4c1ab3dba50000000000000000000c5562d7eede7ca600c585e7b9dc1f0ea0000000000000000000bf25ac12151110000c10c80cdf07752d00cfc841a42b5ad5700cb671bc0ae3d31500cf380b8b3d4590300c9da3c9aa211f5e00cd757e192887dfc00c7fd2270704369e00cb7533ab696bca600c5a5aa40711452400c7f950d9f710b9700c173d0abff36f5100c1106bdd5730c2700b7c903bc58c8d3e0000000000000000000c7e8bf6d37ca4f100c7f5f7664221b790000000000000000000c557739edeebb2000c587407eba338520000000000000000000bf217b1923640f400c10cb53640e022000cf22cfdf609b6b500cb689d6276b670300cd902abe31efe2000c9dc3002d6a290a00cbe0ffbc1f60c3300c7ff28ee39a298700c9e42cea711e4fe00c5a70eda097418700c74b7e65610966600c17433be71224ef00bf68a93549a8e3600b79fa1c6754f979⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨472,92636,0xc537bac03bee471000000000000000000000000000000000000c1d90d6bb7015aa000000000000000000000000000000000000bd0160d9e43da9200cd2255da8a72ec100c7c6d348e6ff3d500cb89376da266bdc00c729a623e0aa0e400c9d3cebd246b28a00c53e2f5e9f0730300c7d4b4e608628fb00c3065ced723073d00c541baa81807dad00bda65515223b93d00bd5ee7ff6a2b18a00b50a11321dfab39000000000000000000000000000000000000c54006c453f16e8000000000000000000000000000000000000c1e76a9122cdca9000000000000000000000000000000000000bd0c6a9c582396000cf458752b00b2a200c7d24e2e371837800cdb8e16da47e42100c7311a7c574f87100cd0641b240dea3100c5468084627b52100cb06c2b9c54b61000c30d9a7d2b071ac00c768ba5048318ea00bdb392250a3320400bf89710e9801a2000b5017a5448fc3bf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨945,93015,0xcb97e9b61a6803900c52a122ade9c1f500cb12ff6db31d1b100c384d31bb8ed3bb00c944f3c7cff7bdf00c19d9f731865c8b00c7408a9c4165d7a00bf4c1e09e388bbc00c3a4e4bd996566900b9e1d365d27525d00bbc61d70952c41400b14af0deba90af8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨599,98368,0xbf0f3a578fe477600bf1771874d7d9db00bf1cd6d75c7524c00bb5cccb5af5bf7100bb8f8711aa9444a00bbac6e84f56595f00b5034597a9ee5ff00b7047cb14a7ec5d00b751fea58bd8f1500c753b31142314fc00c1d50843cf9ca4400c5b0b0883c666d100c12054ca172163800c3e1db1cfb73b2900bf2083eb9d0c0bc00c1be1b7174eb8ed00bbbec5f1faf858d00bf119346b0c881400b7816e16751e3ad00b73bba20036aadf00adf90128fc911fb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨332,99462,0xbb5e0aa053f8c7100bb6772a1e4c8a6a0000000000000000000b7de322823e81ce00b90dffd63d8029e0000000000000000000b1a8faaf4783e1000b37763ae38d50f900c3b9b31382ec05f00bf2b2c68dca053f00c316c1265c8272e00bd6d22c9a25900200c135daaaab00c6600bb6dfe69e6215a800bf2424b9a42b43e00b92289afb4bdd9300bb81f7ac4dda24500b3fff18e85f9dab00b3b3067c45c0a4900ab3c5f467f908ff⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99626,0xb7d12d423070c98000000000000000000000000000000000000b55503e2a29c0e1000000000000000000000000000000000000af71a584b4e44ba00c11e7066efeb16f00bb80a8f63916a2100bf6997d56da4c8900b9d63e9cb9388d900bd93b3258965bd600b7da6da0576996300bb7f96e2aa3cb4b00b5775d4f89e4c6d00b7fc42da8e49da300b128bfd70e08b3000b11501d45d1d06600a7708f6c11f1b18⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨458,99910,0xbd78f0da05cc00300b7f4eb68d63e43d00bbda0db55d254c500b730d9ec9858cf300bb06b77fcf028e800b530428998a68e600b7e989efac1141d00b1ccf6cbe44402200b533344357140e600ad373db691ca5dd00ad47ae4a575ed9a00a3845861c85c6d2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨328,101064,0xb1652441fee742c00b16fe87f3289c7500b176fab741fa81a00adbd23aad49267200adfe528fc9d172300af11bb4361ff83b8aa736de8ade9eb0200a93c5cc3d30a13a00a99cb590b4ae3ab00b9f167c6b61915800b5455936172613600b9345f331c590b100b3858762ed5784e00b74e76ff8fbdb1100b17bcc018412b0200b52d3e6f0b73e7600af1d83f84f5742400b164e0d9226216d00a9d7aca0da0754300a9892e7776dcb0a00a125217f5ae0f51⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨300,101988,0xadcb19fe69dffab00add777bd6636e490000000000000000000ab300622db68b9100ab579bc85f112350000000000000000000a50762ab321b4d900a5cddba8e5691c900b73fc04d14ab6cd00b19d70b0f5c8dcb00b5898f1c58b2a0a00afebf1b9f72888a00b3aa3af2c420aa200ade012b37ee849500b186ce4a4079b2700ab71ec01c4d363b00adf3f74cd3672ce00a73b19be49ca2e800a7145c21f9cf703009d860d1f0f379ff⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨359,102111,0xab3015dd09570ad000000000000000000000000000000000000a7b1dbea3decd67000000000000000000000000000000000000a1d0fb8f832277300b39c95d2fdf22aa00af08acfaef890cc00b1fc1613645983700ad3b8ee9ce9514300b11479b677b8f2800ab36287bdc3497500adffbe192b9a3af00a7ddbed3e615d0a00ab4a204642a804e00a371485872c489200a368bc80bd58cbc0099ce18ed40ea337⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102323,0xb10e2e9ab9933ae00ab575d1b0a5647300af4bcb01c226d6200a9980d45108e69d00ad670cc5df1f1b700a78d9680edaaff900ab46bfd7790e17200a5266971047c5a200a791b99d809f748009f8a8fce4a3a477009faf7cfce06615a0095cabe7fff08354⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103032,0xa3d82101ee0220700a3e5991deddc30d00a3ee963635ce10d00a1276ceee9e047100a14f9470843772a00a16647a8264306c00999768bd2e0f802009baf090081036e7009d107743f158d9e00ad5dded8bc2f90e00a7bb686c738ab4200aba9aa32838072400a7047491f9bd73100a9c5c74844ecaca00a3f48a119f5b60700a79290704e9118700a1748bb970e6bb000a3da5d32c79d0b9009d3495c79c55f8a009bee044bd2190ad00935bd52067d1b78⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103302,0xa13186b3d64f25900a13969bb3d9e42700000000000000000009d98920db5d6eac009dca76a2d76d4b50000000000000000000976450393cf69bf00993ec0fcb05c32100a9b961aeb78c70000a51762f74ddc66f00a90c600f7d6eb3100a34895a8be1fc2b00a71ff68f075cb4a00a13ed0c8420ef8d00a5064ff6322ed0c009deb1a910c8b44d00a150162de10edd20099a7f78682bff3c009960100a076f0b2008fdae207a743ba7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102761,0x9d86a7dd9c525310000000000000000000000000000000000009b148f5d567b1450000000000000000000000000000000000009500a09230f42ae00a70feb380ccfa4f00a1586e87f10ee9200a54c4af9f2aa07d009f9795d17f5f57400a367458b5276c82009d8e59e5f12bbf500a14a522129674a4009b308bcb0f53e5f009da5651929f5a030095c44a28c260c4c00953c77175c6584d00890b38569285681⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102710,0xa344c7e1133defa009d9b012809be42200a18c1d0fa0cab82009be4b722d1d035a009fa82fe95a6d0670099d1347d1a0fbf7009d7a80a5e3efcb900974b153615619320099b45fed520fb5e00914354215abdb1e008d78cceea6d70eb008186b3a1a122e49⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104049,0x95c9f9f4e92151a0095df7c43913b4320095eba9f3f56922b0091ca6d1886eb99c00931d9d845a388a000933962179b20ef00087aabfee5a624dc008bef5bd91a583cc008d51cf7eae6099f009f7ae1f57535b520099dcdc4574399cc009dc53c3c76290ca0099126973a128fae009bd2d69c9f59b1d0095f3f648740a26d009982d76a0ef239100934aecf29404792009578e382ead9b2b008d87187123e347900856b5200dd77d0e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106057,0x91e32735a7184fe0091f7453d64d7cc800000000000000000008de6f07d740e23b008f2c83519cb0c0900000000000000000008341722c5e52a470087fecc6a7cfd830009ba0c0a61dd5b250097042b8713a4c2e0099e84bdb795a8f6009524acf5748bf9a0097eacb406841a3a0093025182e99ee330095913521254b177008f4fb71d44ca78500919ef89d71e2277008993d840309be3a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107380,0x8dfe225a2e9f9010000000000000000000000000000000000008b13c10955f63610000000000000000000000000000000000007f4b770e4e48aa30097b7b41c75f27120093111040fa54dd60095fcdc81adfc0d100912f42afb200d280093f8cee94ae638e008f075c2f59ba9480091983c07959936d008b49efae767a899008da30991f255c1000853152edbb203070000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108479,0x93c3200380ba584008f16f1e4d483904009301ce9d6e03462008d314117515b447008ff48f542fec455008b009af64737840008d823482705fa3200871c9ddea09c5c20089583efef7a59ec007b8c424570acb020000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 42449728945525646600369276399762127096357649067639190409649382901

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

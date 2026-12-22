import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,29⟩
def factors := Factors.ofNum 4297 5341 4484

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34f7c238a8bdf9000000000000000000000000000000000000d54f7c238a8bdf9000000000000000000000000000000000000d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨65,65538,0xd57d7fc8a4e1b7700d54f85ae7e9746400d5fd261ed65999a00d5bfe5984f9c3c800d753394e34d18f300d728e9503e7c42200d7c23580d04ea6900d783ffe999d827900d92334c73533b4200d7cf4937a4e5ffc00d91f36599c5f6bc00d1c2dbdb3a42339⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨54,65538,0xd77ae408490e9f600d77d847329ca4a100d77f3e130dfcfca00d73d245596a71d700d74adbbaf8824d800d752ac79d4d7efe00d1d4841197730fe00d3f27e03bcdeb7000d540f3ee3df49be00db8022a4b1e508600d760f44bdd1b34700dba082252d4e8ae00d77c18d27acec8100dbb120bb9dbc02900d7806af346b93ec00db9f64e0ce80dfa00d757a213c90742c00db3c852ace99ec200d56cd6853ed01da00d5d8f6225cca57400cd59b454d07455700d77751d425cdf7e00d779f23f0689a2800d77babdeeabc55100d739b53224ff63600d7476c9786da93800d74f3d56633035c00d1bf49cfbb415a100d3e7e0e2cec5dc000d53ba55dc6e82e700d9148d937ff961700d75dda797bdf38f00d92c489c952f66100d778b200e7d0b0100d938c8ff56ab44b00d77cd8bf237897300d92cc83b267daff00d75432f0575f88c00d7ca0ec36c8d65100d56787f4c7c3b0200d343e01e56b003800cd46f0705d88112⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,69344,0xd5f8e35a8b3eb4500d5fdc52068aab020000000000000000000d53a058af6d25cb00d54b4f2ddf766500000000000000000000cfa9aa76996687200d17511f0bc1e7ea00db9084f73b65ce400d75e51534e30d2700db707b278f2540e00d73d2f963e4d51c00db3a8e0b121c87900d7008f1c0c2673500d9da44c448afa3500d55687df8804d6100d908df29ab74fa300d1f4f5d24d8e1fe00d1e23b2af80d17400c9a942b9b2e9d2f0000000000000000000d5ed138941e080300d5f1eabd168bbac0000000000000000000d52f84b8d211f7300d540ab1e2ae663a0000000000000000000cf6a8850242f5da00d153de6783fa5cc00d9233b262c0e26000d757b6c605cf3ee00d90cc52179b972300d736ceae2c7ab9e00d7cc42fdf2ff2da00d5f53ca12bd1a3e00d75c7f361c7f7ae00d54bcd7310ffffc00d58619a859ffbb500d1d2c22f1602b0600cf5a6a16e08c4c500c92690e34ddb281⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,77019,0xd3e9bdfd31b714b000000000000000000000000000000000000d3073c8ea0ed327000000000000000000000000000000000000cd8db20ce00a37a00db03f3a99d85a3800d5b66ebcae85a7f00d9acd6e17694fa100d561be399236d5d00d9422228ff969b700d3eeb063b88551700d7a31ccaa27ea1000d3156e16724f78100d5852b04c203c4b00cf354ddb4dae59400cf376539ff3e7e300c5dcd44f4de46c2000000000000000000000000000000000000d3d0fe8e49a5b8e000000000000000000000000000000000000d1e6afcc652d489000000000000000000000000000000000000cd33c5b3726b61e00d77cb231fe9ade900d5a6f3bdf40098e00d73b4e58a7f0bdd00d5538667c713b9a00d5db4e9de70e0de00d3d5d70970d0aea00d536cd97800095000d30138627ca769200d321b64571f803300cf0471ef421773600cbc59e0ba5f7b0000c537a294d69b229⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,82763,0xd570a69ae4f4ffd00d3831a42eaecd6c00d51c51072cfed2300d31e419c4d10fad00d38949bc8c003fe00d16261b9923229300d1d01a3eeca744e00cf4ce6905e81f7900cf7743cd612dd0c00c9e986482c8307400c7f92c15a9dacb000c12034b2ced66cb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨342,87317,0xcdb86b966223b7f00cdc4f5df241689700cdcd324b63c96da00cb312fc2c56964f00cb6042c2cf7f20100cb7b1541a72f3976ac3560000a8706d900c5bb41cb6f26c3c00c729657a65ccfbc00d5725d5fdc0a59c00d129153634fdb6300d50982fc62df8ec00cf9c11bd9b47ece00d34dc843ca3f36100cdd2cebfb505d1900d1586c01366e2dd00cb8c1a7cff08fed00cdbebc75aea9cc400c757c458d40792200c59ed742a82d94e00bd451211f71d17100cdb97c35f81fefe00cdc6067eba12c1800cdce42eaf9c5a5a00cb323c751b18f4e00cb614f75252eb0100cb7c21f3fcdec966ac35d3a55739cf1a00c5bda162401025200c72a9545ce41ac900d3e37b2bcd49c3c00d129b0d6c8515b600d35c9a66c550fcc00cf9ced6ba9d667d00d1b85932fcc617f00cdd3df5f4b0209900cfca91862b4429f00cb8d272f54b88ed00cd2f088a777191400c758f4243c7c42e00c50b2685e1f154200bd493b356278018⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,90554,0xcb15e0b7254d69300cb1d5cb2ef1667a0000000000000000000c788c55dfc03a9400c7c0a3d476488060000000000000000000c117d3fe24c15c200c324b61ffe2412900d1fa4c95a43366200cd9039c1e5a91c900d15e000f99c247500cd0b489fc881af600cfa7e4de4dcf72d00cb2290ed787f72700cdac68d24a158e700c7e5d14fdf774b900cb239aca04a137900c3a3fa3f8b9277f00c1fae6b0e95c9d400b9897674bc7e8f40000000000000000000cb171f29964b2da00cb1e9e4c568337e0000000000000000000c78abda70b5d7ec00c7c2b1a827caefc0000000000000000000c117e98265b1f8300c32631c1f3f622100d14b50d7ce10b9300cd91e660f61ad0600cfccc6d213efb4c00cd0c697517b8be100cf18315683694e500cb23d4aca726c5100cd1d394b80737f900c7e7eccef476fd800c98880c3e72611700c3a5af261cf338000c155fa74084bcdc00b972e4f2e64085f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨464,92122,0xc75e1ceb7586fa1000000000000000000000000000000000000c505972f70fd1bf000000000000000000000000000000000000bdd3c004a874a1700cf43ad5ef6804ff00c9fc2512aefab1400cdb85cf28a9f5e900c94dffbd6d3771800cd06b5d498a458300c76576c7e72a60f00cb069dabfd8891200c523a30a618c80000c760d9e341170c900bfb0a5d66c6411b00bf29477fc65626900b5a04e43c64e1a8000000000000000000000000000000000000c760360bc6cb799000000000000000000000000000000000000c5070d11c735b63000000000000000000000000000000000000bdd0f305c0337c700cda822fd628f3c600c9ff4566854882200cd22332a3eb7c1700c95006f6477381800cb5b92835763a2200c767962d27d912700c95dba29eb94f7400c5252d7c206a43100c5da599f27baba400bfb0e18f619cc7600bd92ab70462e05c00b57bb3eee2145f7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨553,93056,0xcdcdb570df8ddae00c7409446d4d590300cd3692820c1949d00c5a02167e879f3a00cb6c5d1ba8859b600c3b3bc109904f9000c960f368101ae5a00c14e31d7e63517b00c5b70226ad2f13700bb82a863840eba700bd67d957aa604f400b16fad8c831eec3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨769,94306,0xbfcecdf43c9ea0300bfde393348dd99f00bfe859a3878c34200bd1a8fc3d693e9900bd49d19c307adc400bd64becc1669dd800b55fe8f771c67be00b7727077eae0fdd00b7ea21c9711b90600c7ed52444b323d200c37f8857145026b00c74667f6c27533500c1e8303cba0c15200c574d9228f6eda000bfef3fd988dde9800c359cfe488b322700bd75d4f7715c0f500bf8a64749f77c5e00b919b143af720ce00b764405bb1b144300af222073ff49df200bfcecdf43c9ea0300bfde393348dd99f00bfe859a3878c34200bd1a8fc3d693e9900bd49d19c307adc400bd64becc1669dd800b55fe8f771c67be00b7727077eae0fdd00b7ea21c9711b90600c7ed52444b323d200c37f8857145026b00c74667f6c27533500c1e8303cba0c15200c574d9228f6eda000bfef3fd988dde9800c359cfe488b322700bd75d4f7715c0f500bf8a64749f77c5e00b919b143af720ce00b764405bb1b144300af222073ff49df2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,95215,0xbd0bd08a027378f00bd141b59e77495d0000000000000000000b959f613a813dcf00b99023710de04f90000000000000000000b30364fedf1529300b3f05c9a2b8b2d300c51d161d8eace6d00bfb97b91b72fd1100c3760469487296500bf16bbcab425fd300c1a9758e8dde7aa00bd19e2a96de01c400bf915ef8c71db0e00b9b43fcfe2ad5a900bbf86b4d9d02b7900b55e9ea0ee0815b00b3bf85adada656300ab50c823678d14a0000000000000000000bd0bd08a027378f00bd141b59e77495d0000000000000000000b959f613a813dcf00b99023710de04f90000000000000000000b30364fedf1529300b3f05c9a2b8b2d300c51d161d8eace6d00bfb97b91b72fd1100c3760469487296500bf16bbcab425fd300c1a9758e8dde7aa00bd19e2a96de01c400bf915ef8c71db0e00b9b43fcfe2ad5a900bbf86b4d9d02b7900b55e9ea0ee0815b00b3bf85adada656300ab50c823678d14a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,95231,0xb93fc6d5d942b50000000000000000000000000000000000000b5c415a35926bdb000000000000000000000000000000000000afa4285b4ba99bd00c146e203a5e35b500bbfa2a48fe2029f00bfad985ba93917b00bb409d117498d7e00bdebfb9818144d300b9474a453ee7f4c00bbd6f10c16dd21500b5fc94c6e07254600b92ef75e5169e8300b17035d00a4c34800affded7ebfc4e6c00a7630df3c020690000000000000000000000000000000000000b93fc6d5d942b50000000000000000000000000000000000000b5c415a35926bdb000000000000000000000000000000000000afa4285b4ba99bd00c146e203a5e35b500bbfa2a48fe2029f00bfad985ba93917b00bb409d117498d7e00bdebfb9818144d300b9474a453ee7f4c00bbd6f10c16dd21500b5fc94c6e07254600b92ef75e5169e8300b17035d00a4c34800affded7ebfc4e6c00a7630df3c020690⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨586,95056,0xbd791c50451e9d800b9243204155867b00bbf04afb00aa8ac00b77292719f93c0100bb1bde97eed518600b578a3479ec5c7600b90c48be39dca3800b3187fe14bdbdf500b5484701f9c4a9500ad4cfc643c1607000ad0cb9d836244f900a341229fe2ab70d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨338,101209,0xb1cc4bc60176fa600b1dbaf0314a278400b1e5ca30f63c10f00af081a1e8f1f3b200af33c13820347bc00af4ca0a3810edea6aa7213e8ff033c5b00a944ad6bc77f7f100a9b0d058613e29900bb4486ece6b81e700b5b843c11b905c800b98ff1f4959837d00b504dc7495ed2be00b7a94342967462000b1ecacd1b2d10d500b570105613cc44e00af5c692cbbfbdfb00b18cd4ad8483cd100a9f2fe8676d863f00a94a0debfae4ee7009fbde1b4ce8a3ef⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102265,0xaf0ccdd45aa3bbf00af150fb061185c40000000000000000000ab46b5fd248fc0300ab7900f4ba694f50000000000000000000a3cea49500c931400a5b407d97eea5b100b77be9b38a8267000b1fd046359e8fd300b5d04068863471200b12b7017252552600b3ec8ef3b4f575c00af1ad0d54da599f00b1b28f79d097cd100ab9a847ffe60e1000af0092847aa651f00a7359f1ced3e83100a5ad693cf98bdde009d16041164652ef⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102434,0xab44d01e29cb664000000000000000000000000000000000000a7adf1893e9483d000000000000000000000000000000000000a17909c1156a8e600b3bd6cbaa1bf49500af28094c424c49f00b3103ce8d09faab00ad5cfda180b94fe00b1226b37225433d00ab4c53fcb62df1000af03529aecdbc6d00a7e2ac0a5a1b99900ab37a985085a64d00a345ce736d0ebe500a1fc4334af578a000992cefac8103db1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,102605,0xb10902964b9cf3700ab5d0b1657d112c00af433875f8caf7800a99a6f773ac409700ad57209340777a200a783a8e063fe8c400ab2d2d5b559e52000a50cba48729bb3100a756d3bb43db967009f2d1192f007abe009f0d82db77cf97500951881ecc233c4d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨316,103672,0xa39b655a25f9b3c00a3a91d18759acf200a3b21f82173ca54009fd01cc51f1254800a10e0e52fab942700a123b52bcff00296a97fefb3d7dfc9f5009b1af42ab1a7686009b7826d65d9912400ad3d66504e26cb000a79bc8ebf29bd7700ab7e0bc5953689d00a5dcb392b77c21000a98d1041689b15b00a3b842da050f69600a7507a42db56ddc00a13172768d38f3d00a36539850a873a4009bb1308ad66d92e009b2cf2d996837d70091880d38bc8e792⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,104529,0x9fe313ef8e65c0a009ff1d315206e5e600000000000000000009d2172af1c8642a009d4d6696c07e0890000000000000000000959c5c0db17219600977f79da2efe83f00a9733daf659883900a3dc58a2503595900a7bc03fd521bb4300a312558eb5a877b00a5cd81aaa0d89ed009ffc19e08eb0cc700a38f99b58fc38b9009d6aaf28cc6dc66009fd1204d0737e9400990efbf33f4c76d00978998bde92af27008debae39fc5312a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,104559,0x9d25c1df971dbdb000000000000000000000000000000000000997fa10233b14b10000000000000000000000000000000000009351ff76eabb44600a5b4528cfb663fd00a1160458cbfa15f00a5055e05a256cb3009f41529b8cef61b00a3118e82704d7bf009d2c7de2a260086009fe01be09d133f90099ade8f11bb9646009d1c990c9875c0c00952073afe31ad140093d695ebd190c57008b0d7cd94b7b229⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104631,0xa304a34a8187f7e009d49755d07db27600a137dd524ffda44009b7c30f3ac3e755009f4529402fcc68e0099610f0ff74ad0c009d18d1d75ffb4ba0095e3196bcd1570100993bef4ff00c0ae00910f191b1868c50008ff6f79d4e3d6fd0085d64529d8fc9ae⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105298,0x957d74ae0dc5bf30095896a9b96a154200959165fc07d1f160091b37f7b25228a20091f56315232dd6300930d5157d82e7b60089da061806d7151008d12b3a5c138dc0008d60f564c7532a4009f34f0686e6a25f009985817266a88eb009d6e4f463246e2e0097bc4da412cfa10009b77fc97e5e7800009596af2c2d0bd0c00993b85c02a203ed00931905acbfdbcad00954f7ff7a45f416008d9297b482237e7008d0224cf5c428a40083550a15a12d847⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105576,0x91c482c87774e960091d1ac380a747d400000000000000000008f13ba21258b384008f3ac8752fb67b6000000000000000000087800b758de7aa900897b19cdb1f89d7009b64ef5a7cb51820095c184954b12ce30099a707988245fc0009500af7218ee8170097b52ec7ef5f12a0091dab53cc285685009579982ba0e161d008f5461d5b0b19830091bad7eb34831b1008b03e5e561ac9f900895ab3fe1e3b2a8007fb7622fb9d9987⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105002,0x8f0cd155cb9d8bf0000000000000000000000000000000000008b5f2efcfafcc3a00000000000000000000000000000000000085065f2d989e261009795e84f76a7a020091ff8f330434e9c0095e3c408a081d1b00912634ecb757c9d0093f8bd28781f2f2008f12d06f8890fee0091b9fcf7e049cbd008b88e277555b31c008f0532d88105d08008701484e653b15b00851bef34f8dae5300776124a7d14d546⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104799,0x93c507105db9de6008f1d5fdc7a2d82600930ded1640087ec008d47d7686eefe1c009117c71bef81d81008b2ddb2cc11ad83008ddd3ced0488e6f00879196f5821a8df0089fee6b9bfa352b00814298eb3eccfd4007bf5b014d6cd586006fa136c2865916f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105976,0x87174120bad63d800872535fd085e60300872d1cf42237be50083023d9205fd4d7008346a76fe95b72f00836855d795e584c00779d1e41d368858007beb12624ac468f007d4f76936300e0a008ff0c44fa99e6cf008b37719c36df029008f22ec840daa79c00895de6361c73d88008d22a17b5eb03100087327f5c727711b0089cc85b8e59369800837d9d0fecf1409008599a7d6fe91ace007d84a0ab90a71fa0073820bf451220f300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107848,0x8317d3a720ab02700832469a8a95c57000000000000000000007f0394bef36b962007f471e212f95c2d000000000000000000073372d9a5b930340077fa60beca10fdb008d025c11f14b6780087418eb3cb084c8008b28e66ec9a9b6b008561bc8d57614e800892201a5cea8fed00832cc464ed47f300085c6d0ac69f7384007f70c57e085450d0081b4ef8ce77ed2700799109dda086b9b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109064,0x7f1ab50ac7f04760000000000000000000000000000000000007b1d84289e580950000000000000000000000000000000000006f40e08e668947e008902e2c87c65ff1008340ac03e430b5d00872643b47baaca400815cd227735c70400851c5b51d375e72007f24af45d7483c10081bb9c7665c314d007b5c269351528dc007db0091aff5e62a00752eae7c478723b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109981,0x83faecace9ccdef007f38d38fcdc3a3900831d34e1756ad79007d5041f18e3248600810ed2743bc0806007b1294b64659c5d007d962329fd179fc007722be902ea949b00795e6292904b320006b7f99ee61197410000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 100608965353675919131025565253753803628829375437026648776777418

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

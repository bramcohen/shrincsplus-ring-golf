import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,27⟩
def factors := Factors.ofNum 5476 10506 6188

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨688,65538,0xd5be28b46690fbf00d5bee717dafd1590000000000000000000d71fc05dfbfa70500d722546a00f12970000000000000000000d73a88d9407d50c00d74e58aebd4393c00d904088229e11be00d3f98a06d84fdfe00d95b14188e7f6cd00d551833ebf960b600d9ce8cdb566772b00d5bf68cdb83338b00db32fe559ec424200d723f741968efd800db8e11a48c1be1000d75a78afe95d23e00db9a2135841093500cf976938169f1bd0000000000000000000d91c195a876f49700d91c936ffd8ebac0000000000000000000d96e45a2e6a873e00d971942090c61e20000000000000000000d98f9062d082b5000d9a8f8dd4b17b8d00d76bd53495c627e00d7421958ba7998200d7e59562279748600d7adf96d0b7451900d9436c4b4ec7b7e00d91ce69cc3aff9b00d9acb573e08ffdb00d973ad47abd717400db14026d36d786700d9b885a8cbf641800db086687ee181d700d1b625b3ea875cf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨855,65538,0xd712db03ee068ca000000000000000000000000000000000000d5dd7f8f3b64f2e000000000000000000000000000000000000d3822c5fec4cecd00db1603001bde01e00d5fec644e324bc400db2cbeba38c1af200d7124a5b29ba4c200db3759e1687d45200d713c56714f143c00db27c97b7416f6000d5e5be46453295c00d9b5104b7d9c7a300d3d3d1b55aff3c200d3ac1845e8ea48800cb5b28233707ce7000000000000000000000000000000000000d95e02536aeb5f9000000000000000000000000000000000000d92fc78cccb59c6000000000000000000000000000000000000d5e7e5e524d1b3100d989bf8390a3cd500d94570070a2ec6800d9aa94a3a2be21a00d95d6fb866e17f600d9ba6797a94918900d95f2eebb3c443800d9a57ea2c466aae00d9351103db96e0d00d937212b040b0be00d7284d9f22ac60300d3202e29015c77300cdac85eb660ffd2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨544,69814,0xd986d0293d08b2f00d9303323be5800100d9653a298f8dea000d9104dd6e3bde8300d92ce1326728f8100d7aed0aade140bf00d7ba0e87a60910e00d712285b79f5e6e00d5ccc21a44244b700d3519a1c49f65ed00cf00ce0ce77482100c90cbcf4c01e2f4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨430,77954,0xd56226bff9292f300d569c61729ccff700d56ec7acd7a441700d33878f30671c6b00d35f3d741f3c0c500d375544cfda2b2238cb3255eea65e09800cf0a931df078c0e00cf7314ee73a271f00dba135296d5241e00d75dbdccfed0b4200db51584009699db00d713d5b346d18c800d9eabaafdb84b3500d57230cf6b0c57600d92e25ab6064a9200d38358a9f9db0fe00d5f7a47f54f48d900cfb30a7d141bcfe00cd5f66e40aaf35a00c50ab9c7bd197eb00d5632d0fcc895f800d56acc66fd2d2fd00d56fcdfcab0471d00d339ba665939f5700d3607ee772043b100d37695c0506ae0e38cb3fd70f9ebc6c100cf0c996fcb14bfb00cf751b404e3e70d00db2cc6cd75f02e300d75e96961ba50be00d9e8a1fd65471c400d714877238559ec00d964d18cb9689a700d573371f3e6c87c00d7ba519ce06e7d100d3849a1d4ca33ea00d5743b70bb805cd00cfb510ceeeb7cec00cbf123370a8a6af00c50dfbb17e108a8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨662,83728,0xd3040a20ec59ae100d309969edf00a6d0000000000000000000cfac7697bb48e4c00cfdf600e5653fa60000000000000000000c7c38141254f0c800cb3b03367f14bbb00d9722cc55b533fc00d52e01749c6fc7e00d91611003a7f8ae00d3b907a34a899aa00d7746e48b0ccc6d00d30d6ebb6f968d500d5a6466e360c79800d1008d2bf60c87f00d346fde12dfc5bc00cbe32d5b56cf53700c985853a87ccbdf00c12525d038e41210000000000000000000d305a036feb39b200d30b2fbd621f55a0000000000000000000cfafce72e46422c00cfe2d1aed527c6d0000000000000000000c7d4f8af5c31ef900cb3f2628e6eca5c00d90c339234a6c7f00d52f92d9c4e3fb400d794f7a7f53e8c300d3bb6de34822a9700d7103300f95a1ab00d30f09eaee89eaa00d536803a3446ee300d1024e296cc647800d1e48522780076300cbe7b202f8c75ad00c92051cbd5e36e500c127a35d6a995c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨704,87406,0xcf5f43c5a321056000000000000000000000000000000000000cd193a39233c2f6000000000000000000000000000000000000c568de77e6c61f100d716eb1b65a241400d1bf7a717e115ec00d590a90ee0b1a8e00d13795909ba0f4300d3fcb25598564b600cf6590db381dd2800d30e51be79dc72700cd3666f5f4df5e900cf79a99da9d865000c7adc744674aa9d00c5ab0c4b09a7e2100bd02dc30789f1a1000000000000000000000000000000000000cf62a0ed98d4ac7000000000000000000000000000000000000cd1c7e1b1b93858000000000000000000000000000000000000c576058f98c111a00d59563facba7ef800d1c3314a5cf86a600d524bda5fa9f64200d13a4bb9092422e00d37518e4f81ee4500cf68f59d75a9cea00d18f2254dfee97200cd39c9dd5988c5200cf195ac7c55365700c7b4eb12727d11b00c53fe3a98fc296400bd071779991f6a4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,90291,0xd3133a352b1764f00cf2eb0a5559e44400d17f7eda2b3757c00cd950967de8f2a400cfd0e322e132f0900cbb434e63b2239d00cdccee6e9035dc500c94ea3f0550bd9900cb16f3214c9f96d00c31e19e71649f4e00c127b0da7c636b900b75e5346bf09a19⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨653,93318,0xc7b8e2795a3d09300c7c851ff0508e9900c7d2753e2ddf77d00c3e4ba96081628900c521af459ef3f8700c53ca5a6e1a596b00bb553e37d95a80200bde63821867151b00bf4bac9d7691a7800cfd8cafde6ca55200cb715111dcaeb7a00cf3af4c320a835000c9d8570ff9aad2200cd66a9b9ddf36a300c7d95d5df9e162600cb42408e01774d500c54dc1a798968ae00c73df736dec649200bf81e067763342000bd42a6f4f6cf96100b3c0616c79e206800c7bc9eb04e1831c00c7cc0e35f8e412200c7d6317521baa0600c3eb175c93dd45100c524dda8e4d786c00c53fd40a278924f38bb71fa16f9833b000bdefad2b3b85d1e00bf506722511be7a00cfdfc1ea7862f5000cb73ca2b0da741700cf41ca994d064a700c9dba035cc5d41400cd709f714e684bc00c7dd1994edbc8b000cb4f5aa066b624400c550f00ade7a19200c75699437e0686400bf869aec50bd82200bd5619b5bbbb6a200b3cc262bddc2cb2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨595,95938,0xc3d1f09585ee15f00c3e206130ab22090000000000000000000c10484b11aa575e00c13783d3b8aca340000000000000000000b7fdce59520ec3c00bb2b5292385ef2e00cd0a054f965f11100c79ad440709303500cb58846207bc3bc00c5fdd60493f89ba00c97ca54a49b20b100c3ed3d7874ecea500c751e2f067eb13800c1599c1b9b497cc00c3700179990fa3900bbbd13893ddc11300b98a2f36625d39c00b104c8eaa8675af0000000000000000000c3e31ebe7bce0c200c3f34a58c6608130000000000000000000c112c5c4708f10400c146063142cc4fe0000000000000000038b94b640a516226100bb45ae68927da4300cfda2c976cb854000c7a6f7b17ff893e00cf330bbbfe34dad00c706ccbd6b5f52a00cd533eaffd3e15a00c3fe90ced61d47d00cb2d22e9921d9a000c16847e7617030100c747fad08751d8200bbd853912cc12fe00bd5f4fa3d01a66000b12aa0293ac1dfc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1305,97240,0xbff5370df0c9d43000000000000000000000000000000000000bd341655a0caf39000000000000000000000000000000000000b58b2addb0dc3ab00c91cc9cb2734ad000c3b550093d939c300c76c65355fbf12b00c30c3d9674e887800c58f10e39351ddf00c10178f997a08d800c3635694e05eede00bd65f42078d18fa00bf9134d711ac51500b79f870d707a30200b5a01c4b548b18b00abe98a6d4002642000000000000000000000000000000000000c10c4be6c7d2a9e000000000000000000000000000000000000bd531e7cef9b10e000000000000000000000000000000000000b7108394e6109ce00cbfba070ed5214c00c3cdd837318bf9700cb44c313599d22700c31c5263c6c860c00c963a96552c3ee700c11350632e3c62700c73cb0a21f179ab00bd85e4cbb2fdcfe00c36591bfcd583b700b7e441e559725f000b972da37831117c00ad55b5acaf0bd33⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1511,97784,0xc90a80f5c171d8f00bff2fbf3d2b966d00c7530bd997a791100bf326c055b1c8f000c57056b9f94242e00bd276d87654703400c34244b86a2b9d700b9940d8c3f23ca600bf58fbb3d7aee0300b3ac81070ea635a00b559ac0704f3cad00a92fa9ca05b7035⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨886,121370,0xbb2d3c0857b0f5a00bb39b97c199535900bb41ed7adac50cd00b70ad2dbbec2eed00b73de24e6f3118e00b75afa3d376335338ad704734166067000afe434b407512b400b14ac579c66e1b300c587ee167ea90cd00bfbc4738d0e4f8a00c391c0d7ece193b00bdb2d2193955dbd00c15be441432c52c00bb478431491a43300bde39d580fe395b00b76d706e1fdd70800b993b78e79cbc5d00b18109874d9c7f300af7da2bbee52c5a00a5668ff79e7a483⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,118119,0xb72f4ef19f936fb00b73b0a09e0efb320000000000000000000b321558e9a0273200b358c96387a3feb0000000000000000000a9e3d6fefbe1cde00ad2028623bc395800c16c0c8dd82844a00bb98fa52ada6b2200bf7f66171e7b33900b99c0fb3a314bc300bd58035cf13802800b7433d93694013f00b9f9ab20feaa7eb00b37dd89ac60f6f200b5dc0aa3591492a00adb1d6c0285115f00ab8c6e4087e536400a183f55b9b14beb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,116081,0xb34274c8a3105b7000000000000000000000000000000000000af558a30538ed32000000000000000000000000000000000000a766fe16e9d82d800bd62eba463d051300b78f20634b3bd2400bb7d0021b8edc2900b59ae51aad4d7e000b95eca94a551d7100b34be50f83331cc00b709ab1eb2398ec00af8c123a5f31fd000b302aa5702252ab00a986f1947704bf700a7a83183bdf27dd009d5e7c166d66d0f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨326,115102,0xb969eab1ba4a04e00b3958f93f322b0d00b78778e4ca12b5200b1a49fe66fecba700b56a1c199f36dfc00af53e2c998ac44400b30eb48d23c52a400ab7e6d44cebc70500adece73bc86061d00a509e9ce4a57a0300a387734fca755630097e36baf63b9d10⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨271,115782,0xab3689240aaa3ab00ab42901c0b8fdd900ab4a7649c57b0e600a7106df4583e30a00a74681cd624500e00a76551d680382c2389d358f46732b480009fbe9ca469dbdad00a1319f0cbc8e82500b5773c353340d3200afa037bb8607c8800b391e0da1e1514c00ada9f20116fd85900b16bbe44cf1c2ed00ab4fd7fc23a0e8000af03732a8c8f5ef00a778df4d6cd454800a99eda67510a6a800a163ffbc2c8d894009f4cab3ec04ea830095492c9bfa65395⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨219,116753,0xa73ad4033af6a3a00a74698f86070ba50000000000000000000a31ff5d7473894f00a359dff9470c52a000000000000000003899c85fbb6142aa1009d1001a18afd58100b17d202830eb81400aba286458bdd77000af953b884579ef300a9a980431e1586100ad6dd1cd348778a00a74ed13e1fa65ca00ab09ed8819990b100a3809b769da42e000a5dcb006c68ac21009d96f9dcee8a41a009b8dffbd942ecc600917bacc9d3fd171⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨246,116944,0xa34b5d464acd48e0000000000000000000000000000000000009f506cf45bf79eb000000000000000000000000000000000000975d82140e1564000ad8270e578ff48f00a7a5d8a8947bda300ab9afb2173a7daa00a5adb03833964c700a97529afc584eff00a354ffee7a1f7aa00a713b49f1cad91e009f88a79fde101ba00a302024780b39e20099766e5e3b7c23e0097b3f94cfe4bc26008d5eae43736eb1e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116990,0xa98c2853c0f991900a3add8b5ded79cc00a7a512ce7d55f5600a1b595c46ae5a7200a57d7d75c6d79d8009f5968e80dfcf8d00a3161235e6696b8009b78c5485ad9ca6009dedd0f5c955268009505d5e575d05e3009387ce14a3d6afe0087e54251e0be2a3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117698,0x9b353a85e152d35009b40ee1d2b20ef7009b48bd38836083f00970b787c060b70800973edb94354214b00975be86cfa35cc3008bbe986398e3eee008f9d5df44e5074600911a443c4d7d20000a58eae7713caa47009faecbf6a44e10a00a3a3205ce04265c009db04671f5303cb00a173d9807007601009b4de91786cad13009f035e0e41a198300976e2a1f4f43213009995ebf74cd989b00914a3469eca4161008d664336b20bb61007de91467e7a8d57⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118377,0x9729b97dde07da90097352bc3193c47b00000000000000000009304aaccf81046a00933c15201f5902700000000000000000008755cc5e224babf008b9d572bf051af400a17e831c93adf2f009b9bc208dbef027009f900ee67c4364d00999b5dd3890a699009d627f4daa70b5e00973d102e986122a0099f727903be2a5a0093608d8dd5817320095ae629433d079e008d4bf0c29a513fd0083a01b5ceb124e300754ec7a0ff863ee⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118440,0x9325f674cbf05c60000000000000000000000000000000000008f140dc9f8d39e30000000000000000000000000000000000008350e2a7ee2e677009d6ca14f07e55d800978867c851d93b0009b7d7ab62b0996600958875e30577b39009952e3e333f6e9800932ef948c712efd0095e3804af62c290008f48f70db69ebf10091a0ee68523244d0087e0c3beb9aeff90079611ca5c4dfa4a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118693,0x995ac2b7ba7c280009374d47d83d8d860097695631ea85b1a009172c5efd39e6c100953d5939ff9195a008f1854dc20ac7bd0091b4baa9651ec93008b109c4fadc30d2008d4bb62e51bece2007f8785aa47c5e980000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120390,0x89a68240ad4d2f80089c06e6dc78c6ef0089cf1bda725fbdb008501bc67ce12dc900855e9e3c380cf5400858c5881b2b76ac0075e3c7f57d184cf007b27cbb98c3844d007b94efc2b15d261009542252516a9515008f583bb185532cd009348bcc0658d143008d4d12ac7a0882b009113cd1f9eb1ac50089d91c160c4302a008d578ae359aefcf0085a93bf70737d8a00876b2f8c995a3d7007bd575bafffe5280000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122981,0x855a2ee27d66e1300856f0cc843d05ec00000000000000000007f74a6c458a9f6500810e408189b489f0000000000000000000716c6788856c45700773103f076d4e6200911a27c33f3ac5e008b2ab215a70c456008f19179ab4cf30b00891920dff4a0f76008bc8788312f2fd400857cdb609685384008913f07d02c7fae008141e5d0f8befd40083376b2f48a35570077e417a556052ee0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125224,0x811a86dfdf663c50000000000000000000000000000000000007b42036355875780000000000000000000000000000000000006d77c3309e3def2008bd5f5c7f61e8e30085ed88a7b015b040089cb22029d1259e0083c66df91d51ce000876b81666dda221008128f988efe86cf0083ad28a23a627a6007bcf496dfebe71d007f00ec85b1255cf00736ca38e8d13c140000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127205,0x87779a6f11e2d6b008187adb78b7de2d0085686db802eb9d4007f61283f3b7d524008315b52679be056007bba91857f2cb36007f39e2ef588aa5000771f4f891eb61f1007970575ae9a16300069c13724222195f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1077332985188849973045229097356973137601034233830910487404483352

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

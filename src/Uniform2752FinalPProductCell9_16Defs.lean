import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ9Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell9_16
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ9
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad9_16 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x23493a7a8b28f595835904ae02a0c794
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1061838554fc2f60d19197f8f8d7025d3a
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x7ff953317c807d233a120846fce5ace849
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1bb2f86a7f558e5cad9bc403af52ff5b5e7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x459872b35d4b53bb2fdbd74046ad8d963bc
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x9409503763767ca0e5b4c3d6b091799bf85
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x11c6e1bc9df0ba3dbe6771ccccdc0786f3b1
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1fe19b04767705843fbe67724ee952122d4a
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xc14b0d719ceba18828e3a18ab1b00b67a9
         | 1 => 0x4191dcbdbced3432ff45a51e0aab4abd1
         | 2 => 0xb475facbfc0753e6b61ce69be9eba31
         | 3 => 0xd165ad77759d49a1ab8e81e606609
         | 4 => 0x878eff1410a5e6c14e6ee6d23f1
         | 5 => 0x4040b7c138a9028d5927de4ee
         | 6 => 0x1990cc5566d87001562cb1a
         | 7 => 0x9215e7c64d52e5f2db56
         | 8 => 0x308a3bb0de3c9bd3c7
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x55beaf7503dc33b02c2bb7245b4bc95be345
         | 1 => 0x9cf9ebb81e785c91c627b242ee552c8c40
         | 2 => 0x9502d56ed39264d0f4d58758b1317319
         | 3 => 0x6cb35362132b4f09d700539d6f4acb
         | 4 => 0x3abdf050672f23f8391065e04823
         | 5 => 0x198f4df3b3aa36b4a4255d9f04
         | 6 => 0x9b22c43d74c78365313a715
         | 7 => 0x35cb8d76ecd34e55c09fc
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2260bf29c79d6611eebc45c1801a0299057fb
         | 1 => 0x290d9c00ac8301838e145e4db72082079ad
         | 2 => 0x1f07a2a82daf749507a8ae41768095454
         | 3 => 0x1325db69e200b88d73672f667b93cb3
         | 4 => 0x97900492f37fcc0eb93565d3e070
         | 5 => 0x3ef0cd947f9e83764e45c47694
         | 6 => 0x173bf6695641dc436ac7461e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x6f08126e0dc2052665f097d9d1cf4d78375af
         | 1 => 0x689eefcf0e624d1191fecab9b9e0fce4024
         | 2 => 0x4583009453c45e365a6b7706d8803fd02
         | 3 => 0x26c75c3bc547b98fa0dd4e2eccba7d5
         | 4 => 0x120fe981d4d985465f287f3223b47
         | 5 => 0x73faf1dfdb92f1f9486a4f1f1e
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x10d7709c0d2c065cc15cf1fac90e5704c7b94b
         | 1 => 0xd8d3b19912d38846bf7ed0befee79b3360e
         | 2 => 0x836850ad14049a06bee13e0cfd6fa8dfd
         | 3 => 0x441dc19a0ea3664b341224543d7a0c1
         | 4 => 0x1e434283f01cd09b763770cbf46ff
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x231720a6b6eee25a7e4093bee10a073496ee37
         | 1 => 0x191cae77edea1df0088c8320d1c1f20a01d5
         | 2 => 0xe27b92b7eaf6f3d4ed505a5560d93c8d7
         | 3 => 0x6ebdb95d69e425781e8a1cdcd908d95
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x42805a5df713f3eb5043545b16d622910b8478
         | 1 => 0x2b5f44dc7dcdea8eb9733d5e56d6e44cf0a6
         | 2 => 0x17052ccb1cb7ffe34b8a8e94aec59ed333
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x761b3b7bf910e7de72363e08e5ba3e3e603dfc
         | 1 => 0x475b01d8556997ee3bfb9c992f4c5de14515
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xdc33b3020aee4a08718a13ad292fea42
         | 3 => 0x1dae0410de3b1180b6e1c3fff1799509
         | 4 => 0x12874cf1d5cef4254b2b07c26fcdcfb
         | 5 => 0x600a4d5442501be6f6204dd7b17e5
         | 6 => 0x1431f39425545942106ff05b1da5
         | 7 => 0x31ab49b156955eccf7c05e2e1e
         | 8 => 0x6274f2ffda21932ed8399857
         | 9 => 0xa7df8fb241a198bf4cc4a5
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x131761253073b60c10bedafb4ce9bd1769407
         | 1 => 0x539b3e34ee880af85558057de450a972829f
         | 2 => 0x2b039c92cbb54b751e51ca5aba9004cdf32
         | 3 => 0xaab82ee4e49eab55daa27987b1b873874
         | 4 => 0x1de8591fb3070666896989cc2c8d6223
         | 5 => 0x42e51e434cb5c214e8d967647b2e21
         | 6 => 0x7e6dbd478bdfa0360d266bf01d5b
         | 7 => 0xd25e9847e9e529de553641b4de
         | 8 => 0x13dcaf57bad3eb220ee8efd9c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x10fb1191ca6eee22484790ee23d332cb703b895
         | 1 => 0x5d2680cc5b491ac6ea72a2580cba19d6637af
         | 2 => 0x133f095796845fea3171fe063084cdfdaf38
         | 3 => 0x2f8c403eb2196b6d6018aaa9ca8fb36454
         | 4 => 0x614fbf0bdf78fe8ed38c7758c2ac0f03
         | 5 => 0xadb3c181df50375ef36911a1403ac9
         | 6 => 0x1170987743571a7df5d6479ef8e77
         | 7 => 0x19c98168d59937d60e9809e6bc9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x73d61ff7eb8f64c895c43476e3b231b0168da29
         | 1 => 0x177e602e7ec77bbd5e5bceb21f68b04353179e
         | 2 => 0x39141888b1553aba8f46e00af2ee96644728
         | 3 => 0x7367ba525da14d2be1b6c5509c30d93bde
         | 4 => 0xccc835bfa8f51de95e7a87fac0c0cb6b
         | 5 => 0x148c438e29d58d0ecee22827e6fab8a
         | 6 => 0x1e78496adf6a2a8bc5506990290ac
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x17e168a9586d858cfbb066c112efc41c65550035
         | 1 => 0x3c54ee0c863a3f178d073727e1e4b9dd8f2691
         | 2 => 0x7cbb504dc211e3876fbbe8c839aec9f9307a
         | 3 => 0xe0f1a7f07d1c6f40952210affba762f145
         | 4 => 0x16e633766e1866b5b7b95e92d47b18595
         | 5 => 0x226c3b49880cc059f335d4778ab575e
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3a923411063417173569a50417440abd866b8a2c
         | 1 => 0x7ef8fc438a02c99c56a0448d2985221df095af
         | 2 => 0xec47f628633e46ff4c1e6b57ec08d84a7c42
         | 3 => 0x18a2c53ce4af113a20144f92e84aca61099
         | 4 => 0x25c9d5dd309ad9066c22a806c5a4f884e
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x7ad21db107d3f9127568be164ae32088a1dfb661
         | 1 => 0xef4728489d5b1fa39a9522839dfd3257c9993a
         | 2 => 0x19c5ef6e7f77fada23585fbcc4d568c430e75
         | 3 => 0x288e929d238c1c46d2b863427cc64221ffa
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xe9c72011549c367a472e183272afff4c04b6de32
         | 1 => 0x1a437b96632473c1cd77b55bc3a38386d9c4c4e
         | 2 => 0x2aa416155a77e171b4d878db80127e3f7b39b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1a081c283796651ce3f2c89919db6496e97a035d7
         | 1 => 0x2be8398a125d4b4c3c59049c5d3903a5e2921c7
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x31917896e23ba5c313284ab23e8849c5d2d
         | 3 => 0x6ab2b1e69e88d9a21ed5cfa5c524b91f6f
         | 4 => 0x4295f1aebddd3a575406fa87d645be660
         | 5 => 0x15927f3b1e55d28e717ca9916cfae49a
         | 6 => 0x4897010e1629ab957f711bb7cd505e
         | 7 => 0xb291ba93ce6cd9c5ea596f8d5862
         | 8 => 0x1620b4792e6bcc842e6d17bc274
         | 9 => 0x25bc6e23f824192abd56b6cd5
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x44c3465bbdcc2814ce443a10ca6fd79d5e14a4e
         | 1 => 0x12cb2cc542986171878bbf7368f2bf737a5ae50
         | 2 => 0x9a950f87b166b56da0753f451ad9f188ecff9
         | 3 => 0x26586eb48d4914b044b6865ebc4799ce78aa
         | 4 => 0x6b7efc91ba96937970f08442b05a173861
         | 5 => 0xf07aac847602792ca84e6909a61e24ba
         | 6 => 0x1c693c2682ac4abc71a3a6c97d39f4a
         | 7 => 0x2f485aadb66c88cb8c3c41fbc1e0f
         | 8 => 0x47705ecd43d49a30d6887276df0
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3d10bf5f55df421a4a3e3d76f55cd0b5073aba831
         | 1 => 0x14ec49e80f14111cb320ba137ce1e01e9505e948
         | 2 => 0x452a91684c7860b509f74a6b7a3ec2f367bbfa
         | 3 => 0xaae5facbf10dda6c3d178b1515f7ecfa42be
         | 4 => 0x15dd1ab5dea72d5170e24ad730ba2515d19
         | 5 => 0x270899935d11b5c11eab814d03dd60c22
         | 6 => 0x3eb6e9646bab450e69ef5388e70f24c
         | 7 => 0x5cbf1f81101b8896c635fa329de2c
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1a0584211ceed8008d48a9cb9657e3174600df984a
         | 1 => 0x546e27e7fb4d6ada7c554c035b0ee48362aadfba
         | 2 => 0xcd256258e2da60e07192b9ffd307320c115cda
         | 3 => 0x19ed7edcac42eec97dd24f8eee09da2902778
         | 4 => 0x2e03f1539f18f605bde1dc199e1eade22b5
         | 5 => 0x49e3280a10d9a86e2911ef5e6f266ef83
         | 6 => 0x6d951f215d89ae2a98fa87b1e4041a8
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x55d302d099bd429066a9f5146bc4e3cbf5ff56fd6c
         | 1 => 0xd8d4b741b92f1fc25d64fdb1abe3460899eb3c36
         | 2 => 0x1c057daac2560abe95ae233d0d051ed3dac8797
         | 3 => 0x328aed2eea6eee45c5862f5a3177e074541dc
         | 4 => 0x525648288c3cac378eb989d9530e1642dac
         | 5 => 0x7bca769f0cd31c6f3183a8bb602bdc3c7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xd2809c8b45b9d71df6dea71953aa56c4a97704c5ee
         | 1 => 0x1c85f9b978f9c83c347e752e95d3cb2124ca1d498
         | 2 => 0x351620d505dd135773733b4af05a9732f6c17c9
         | 3 => 0x58933513815b3a1208ca6adf56b115268107e
         | 4 => 0x87e28c950d0b6cf0a35b27afb733753a1ff
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1b96fcf36d6aaac48b2c0b5076f156f21d979c5e6d8
         | 1 => 0x35c19ef40f24fdc2bbae25fa190333ceed6f10931
         | 2 => 0x5ca859bf35a0af5ae48b7e8744a35074ea4afe5
         | 3 => 0x91d46ed71824c4bb73ad0bc1bcd3630fc12fc
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3484a5bbc0fd26c970122c141d25b49eb6e6f4dec7d
         | 1 => 0x5e6a0acb59042df7a15ca1f4928bf445ae485b834
         | 2 => 0x994fe52ce22e3ef72e028c17d6e9623d95cffc7
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x5d9338ef78bb0e72a3489e68d1baea68ee5ef76ac7d
         | 1 => 0x9dda6b970594d8846854f2fe0dbcbb688a2888cca
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xb2b9ec4c2bfa25ca803d6372264a875928856
         | 3 => 0x180ab59e4b3d7a8ebdb4ab4d3c99ba42db748
         | 4 => 0xf00cd83e8853b12f4bc77826e11eb2a5ede
         | 5 => 0x4dc564b4cd2d8ed90be8d03d1dcfc5c99a
         | 6 => 0x105b31ae91bb2a35f66f7cfcd8b6779a9
         | 7 => 0x283c8a1d0caf8be27a773a9f3422ad5
         | 8 => 0x4fc6ddee52af0eb0be8969192caa9
         | 9 => 0x880d08bfb5d2d0c2f9f53fe8409
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xf7ef92c8ee7d282756aa889248ede8451bd375678
         | 1 => 0x43c1d7089ef1d51b058738e51069da64577ad19fc
         | 2 => 0x22d4a32cccd84da50b5c7fe3b32e742ccbff1229
         | 3 => 0x8a3d94aad2ff24a24a0b6ed9c5d324c5620af3
         | 4 => 0x1838aa702f7ef726d448996946022b296aaaf
         | 5 => 0x362fa80c51ad2e3a1cba5ce43fddb82db15
         | 6 => 0x666ddf8a693292c3184e8f9c0e6352224
         | 7 => 0xaa77cf65a1e30670d167743ad24a3d8
         | 8 => 0x1018fc2d2a86284cecdc334fe693a6
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xdc28a685eecf6dee0fe16959e8d6f335b79670b702d
         | 1 => 0x4b6e2be52391eeb1ca0a188a60fddb75c5fe38bba2
         | 2 => 0xf95a93acc7c6acff61438894b9f3ea276aee5c7c
         | 3 => 0x2681e105067f81846b49209e794de0a578b410e
         | 4 => 0x4ed2bbeba58bbf7f80ddb0f11d25ab2bb6d6b
         | 5 => 0x8cb9d497fd0b7dcdb2a39ddc8d1b2b8a0b6
         | 6 => 0xe21aa1f35f0450c5cc83fdfb1af9965d5
         | 7 => 0x14e61c75231a120329081a2b42c23046
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x5dcfe0ae89515cd2ed230bb18cc8da03875c89e11f46
         | 1 => 0x13061f1a8b7d4c9a35ca88860c43d58692363092b13
         | 2 => 0x2e3958c1d4886eeb7b7687b7c04fd6c9f889e54cd
         | 3 => 0x5d797c9608b1390fd43c6d408003d5a0fd26edc
         | 4 => 0xa5e58140708514fad62f2eee6339f2a1ec47f
         | 5 => 0x10a6266f5091d517f218c81862630dab6abc
         | 6 => 0x18b145e27d114c17d478e0cc5a8be61262
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x13568ad4ec4c03d4b5fa12e868ff65b6bed8f2be1b82f
         | 1 => 0x30db548bcfeb57cc20caf875d1bb2610933421743b9
         | 2 => 0x6505c1086bd66ca0ef030a0689392180a7854bf2d
         | 3 => 0xb637b84ef6cdbfe3db64727df8e41fdbac6cb48
         | 4 => 0x128d8be830cf9aabe34c439682591532b8dcd1
         | 5 => 0x1be4da50d4e54ece990a4af80ccdcb1761a3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2f6e47ea03fb6f78455de31d7c3a91f3e8d1ae903f741
         | 1 => 0x66d4de20d599b6c4ead94cb4e2bd3d55593ff673707
         | 2 => 0xbf63394fe788b143d785f5855054168e43c9b3121
         | 3 => 0x13f55b284996652bd9cd11dfd3abe65ab574c8fd
         | 4 => 0x1e9e762ab33bef7e566d73254888fd9b8fadc6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x637738a54e20be5c3986de6e0a896fc7e050752fa088b
         | 1 => 0xc1cd46863efdd285e0f798d141eb02227bdaa57f4c8
         | 2 => 0x14e0d481f2e73493a36ebef7670dc28cf1dfddfc4a
         | 3 => 0x20dc15e7381fbf60ea963a634705d81c13dab2b2
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xbd565db99ffaaa2015d23b1b1cd95c93827e55c078f3b
         | 1 => 0x154621dbfb474db473640cdc0ad6cac34e2a1b74934e
         | 2 => 0x228ba6c30b74c9c246f536a73e259086c19b33a34b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1515b4e79d981dd8b14fcf3608e5f412c25324f7bf35d1
         | 1 => 0x23918e9a90a6892e8760058411adad8db628b506fb20
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x28477e80e3fea0ae17dd9a5869f41ee12d581195
         | 3 => 0x56b14e670f8c497b204514ad6282f4a4acd62a3
         | 4 => 0x361990b908f756dfa7ea52187830c60ddd57bb
         | 5 => 0x1186f19ba0be751ab8ceaf0b7862e1179b915
         | 6 => 0x3afa75a36985b70c61bee98d2898dd91faf
         | 7 => 0x9115f51b88e613526bcbfce3039aaaef4
         | 8 => 0x11fa842962e3df771a19db73f12306b4
         | 9 => 0x1ea8f8c6bf0c5fbe9e2dc702c8293b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x37e07c2bff29fe2e0d808b9e0c015a262ec3d8fd9962
         | 1 => 0xf4536ef8854b80c5c93482cdc20cd9157200cbf4150
         | 2 => 0x7d988c880bb51ab78e39fd02f50169cc1429d98667
         | 3 => 0x1f27b198fb9b573b501d5c9229abee02c4f244ef5
         | 4 => 0x5756d091307f782b500794a755cff22fb057dbb
         | 5 => 0xc363014eda0dc7478659cf7c9f11a8e34f92b
         | 6 => 0x17156e2634b16a900cc698d70e903353c5e5
         | 7 => 0x266aa64c960a4a52db5874ff273db590f0
         | 8 => 0x3a0b06c52f5290ca2e9a18bda199edf1
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x319df21c451e2b2471b8dcba29c56feaa2a9e86ec8c69a
         | 1 => 0x10ffea40d8b1666e3e3be9809b16c026262e7c5d8bf3b
         | 2 => 0x38324c552d465eb240977331a93372359a97e99033c
         | 3 => 0x8ada45a3fd24b7a210a8cb1f2dcdd0bac500b0d6b
         | 4 => 0x11c395f93f2a2ebc09b9dde82b666a25ff94db60
         | 5 => 0x1fb6e2b033eb36e11707819531365a0fa6ecdb
         | 6 => 0x32f46f2e8598e71ff53f41ad670d76f45ac0
         | 7 => 0x4b5af25fd3a9d88a4f4648c01ca2697ba0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x15246f8c26b29f9dc17ddf4dddc26c6a331c55afe4eded5
         | 1 => 0x449928617c9fab7c9a20c0e25e0b314f486744fdc2cda
         | 2 => 0xa6ad9fa7a14969bfb9f46499eb19ada17a57244fe03
         | 3 => 0x1510e3434b7ed7e35d7b7ed3faa2fd21be45c9d5ee
         | 4 => 0x256314b90107c6eb7cf1e044397a56d2ab8e2ea4
         | 5 => 0x3c085ba5e22fc32a4403e85cbf438eae8348f5
         | 6 => 0x5908c9edb2f8d02d78d67bb10fda3995918b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x45bb28783167173393c7068d9d3751c0df2da2363da2205
         | 1 => 0xb02c0058998e031c38a78508da548d34c4ba3f740017f
         | 2 => 0x16c45ed2f98718d16051ce3cb800ba9bdeb566d79ed1
         | 3 => 0x2910bcb4cce502e437ab348aeaaef7a093b233dcba
         | 4 => 0x42e5e0f543603bdf2f3b07a1cce63101f52f7dd0
         | 5 => 0x64941cb60d620b707a9632d2be4fabfaae21a5
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xab07bc1a73b91487d3d83f5508d52450f5aeb11d9c919eb
         | 1 => 0x172cc16a9d8ffa47866eea57375fd10971b41a148fcca9
         | 2 => 0x2b21d21e2252ca8854a607ed7e4b97412efbac15e6ac
         | 3 => 0x47f75ca6705c4c481c2f7ab0babd6bdf4bd1109e95
         | 4 => 0x6e67ab478f0c0afa43d8c11a605c7cddea3704be
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x166a94ae7b59b53905814d19a35d78e9bd25177833fc467e
         | 1 => 0x2bad24f3c150cf6d355365f0fef3d7718ce4e0ce2cb36a
         | 2 => 0x4b4884f9c3995f6c70ef68ec2ec80c23ea63076941f6
         | 3 => 0x767c2f173187ba15d50a3ac666a10d46373eedf6c4
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2aab99e98f41a07aa0e4cf3f5e5344e57be1698703f4983c
         | 1 => 0x4cb5df8d09213fbfbc0fc76dd24a32c1a6cc4e34f5250c
         | 2 => 0x7c90798ff805635834c4b45d347a83fc1214181699d3
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x4c0752abf251b25ef267864bad2f5f6809871d6eaaf00d43
         | 1 => 0x80410028648301df17436d550df3e60b092940e39bbf0a
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x9139c705d95369805c22241c822eb94069fc5cc875
         | 3 => 0x138a006d8f3420fbce72357d6b639988a977d6c3a7
         | 4 => 0xc312642980e5bdd9953f6c2b68b89c192d2ec9e4
         | 5 => 0x3f2f1e1d58a693ad93294b9ffaa22e547882996
         | 6 => 0xd48aece290cc8aa7071d37d7a7270494c22e2
         | 7 => 0x20aa1839a175f3401ff991494d7609a07099
         | 8 => 0x40bb5379781f1be24c52d285c34ca3dfa8
         | 9 => 0x6e55c2f0246ae6f0cec32621d39ec400
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xc97715ee3d5248c1c3f9b475cbb845c49165538fc0d97a
         | 1 => 0x3710853427a2c98384b026fe0621c92e13777c353189d8
         | 2 => 0x1c4e3bb3bc6b18a62415554665f6cea08b974502105e8
         | 3 => 0x70517f148e568ef24e2657101787f96d2e4379efb57
         | 4 => 0x13ac7033d2b2258290f40aab3777fe71c1a6df9a7b
         | 5 => 0x2bff2589b88aedb537caa46484714576480bc79b
         | 6 => 0x5322531c135914135b1232089d3badadc40600
         | 7 => 0x8a4b5c6d0432efe8c7ebe4fe4100b9399180
         | 8 => 0xd0d9e540fc7e866101f42e93b315374288
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xb2eb69f928078e56bc5d783ab1836eb3464b2a7550cc1145
         | 1 => 0x3d4c8d3e38100e9c803037fc50b25734def70385d04b217
         | 2 => 0xca9900cfcfdb5fcc307b98ec08b3d70a710af0aad9fba
         | 3 => 0x1f47179ce546a6d48d8a9740acd20a57fe639662171f
         | 4 => 0x4000964cddf944b2b099f213edea1a83584a1a971a
         | 5 => 0x7238c3fa60dcf35672f33d8e0532525cd49fe1d1
         | 6 => 0xb771779e330c54add50bf59d8be31d0ef86bba
         | 7 => 0x10f2bc10a0198efb467f43a9108284c7b5fbd
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x4c3cdb7117e3243555816d5b843d2fff56f891c7f73550d04
         | 1 => 0xf751ec0ec5d8f68147e9fe95d4e7c10587e8e01de2142ab
         | 2 => 0x258c65015c26c58f9a9aec4f05d7f30b6d7c9823211532
         | 3 => 0x4be7f32fc0ae0b26a30a184617b64fe7b89bdb30a0a7
         | 4 => 0x86aacc5bf2b75354f9f4c8856500d7da8e42154736
         | 5 => 0xd8271e9c7f5bdbd2dc662c74b430c80fe6a6ab72
         | 6 => 0x14071c0e85184daef2255172fbc81800c71a0fa
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xfb6a8cfbeb875612d8fc37ed8e4f5d1e9e50130ab7ecd83ae
         | 1 => 0x27b0c9f461aff15dc95dfb8afeaee52f82519d60163d2298
         | 2 => 0x520b7fdf4992a03dccf6294bada4b20f9b7d1aedaf0da9
         | 3 => 0x93efafc61466c392d96b0074f47469cbfa76aaa0be9b
         | 4 => 0xf0e893dce7e7c2fdc8ca750ffbe09df765423d9bfc
         | 5 => 0x16a0dec7749286bd1192b3e92c7aee52977ea4bfe
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2689031026f8380a68cb1a5e2fc06e8f66c99a400102b210ab
         | 1 => 0x53861b943ba1e40c59226236e3034554ba1428a9b1fb053f
         | 2 => 0x9b6732c6d4285e291aa00bf418e34bf683cf43b945dee2
         | 3 => 0x103336bafffb77392cb3f84a11044abd33d1c9d3ebc42
         | 4 => 0x18d7ee3428536b1ff5bb4d9b1e802e7de3d810f6dd2
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x50cc5f7e5435f6880bc1d1fa938c7390659574030b388e9c72
         | 1 => 0x9d6285a33ac3164c6244d0058ca75c6e6e4bdeaee773a6b0
         | 2 => 0x10f3098f21e8aeecb84d576975a65a4cd473cf183d48763
         | 3 => 0x1aaa9179654a61873076db2adc7abc4cf683d666b44a0
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x99c724fdf2fc1ba79407d006f53bdad6d7888c7cc952d6961b
         | 1 => 0x1145f14e37eaebb93dbe416d36ef327555e3554c89cb78093
         | 2 => 0x1c0a0721082c11ded61d24d869f77fb79cfd68842bbac75
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x111f38306dd3bc28fa7fabd9f288b6236463f24e143173dee61
         | 1 => 0x1cdfce6e9f8206ef671dd8e045ddf6d42cf3c83a40fba1794
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x20b90f189a82e3f6a69af4c6eb51d649db6ad9f596c78
         | 3 => 0x468f26fd2787b2f10f678073fec804a630dbb37a935c
         | 4 => 0x2bdba44659777ca3bfdf9075ca1a81ffacfd89d572d
         | 5 => 0xe1fddeca82b62a746794476e4d60df3f0433bb006
         | 6 => 0x2f390235b62c471608bf820abaf6855c7f2fcb7a
         | 7 => 0x736ab488c0b8be229443bcb02250f1a3071562
         | 8 => 0xe37f5bb2e5214847165e6931a513d91671f8
         | 9 => 0x181fab993a8752d5bef87323f1461f3a5f9
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2d551879341dd442b0fa58b3fc83b7a22d516d0fc8c7f5193
         | 1 => 0xc6c4a471163a62db8470630672829d31ad8f5abd6d2a2195
         | 2 => 0x65f60afa3d5f0e0eb25cc4aef8c0efe188d41d5f6c4eba4
         | 3 => 0x1923d8f4100639e2d719d98d2683ca9c43f0be1a2ed612
         | 4 => 0x460e66b4b2445fd19cd57cac6f053fad60777e1a71a1
         | 5 => 0x9bd8cb2629115f5eba0bb09b14f5a9e220dc388b9a
         | 6 => 0x1250abc44804ad493cd6b666e713ad76a5878e014
         | 7 => 0x1e550c812d00bf5e88657423964c2bb56d85de7
         | 8 => 0x2da0442cc833bb50e2f616e741186a2c10c8a
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x285ed6b6f8875696ae9ccc1752a8f570a607988ea24dfc49e64
         | 1 => 0xdcc34883c75ba813f3c0421efd23bdeb5101a8529a8ea1e24
         | 2 => 0x2d5b96dbe5e91ffc4a42a5640668ba37396ddf4dcc46ff9c
         | 3 => 0x6f6823af884d6794a2c0dd6976c32e1fab1a9f3cf51dc3
         | 4 => 0xe2ca8c6ba2d8d0dceadad1dbdff07fcf9fea38ee0590
         | 5 => 0x192dae7cc9cad2f30e6e56ae61aa984c9037c8ff9b7
         | 6 => 0x284410fc8be503b5b66991cba707e3f6f433d0668
         | 7 => 0x3b4b39a73f220a54e3c708b7e42410c8245240e
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x112b58dfc66f816d0b1c724ed4b648bac8cff86a22b370bb3866
         | 1 => 0x37706eedab529117a8c640240154449f41c65550081e808d57
         | 2 => 0x85ef20b9159f0f6ad18c978c23fccfc97dbf13279930400e
         | 3 => 0x10d598bb2f9a01b72c8f8cb20fac7e87f78ecbe66046ad2
         | 4 => 0x1db9e7d83f83fcb52f0f3fda203c2a66152fd7902ad93
         | 5 => 0x2f82b79286c9c985162d623bb2b0f91242131d3c672
         | 6 => 0x4629a05680b7a684ebfde6d50308a0aee67e1cff5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x386f4a1eef6cdc32be007c4dfb211e09d9e841c4e02d2aa04831
         | 1 => 0x8dd60f2644f19967d24a7df0fb2620d15327c01d56356cefc1
         | 2 => 0x123ad098b603cc4368780be34a4f0250d8d7602be5b278885
         | 3 => 0x20b66b8467466ff201c713b3a6bcd9be1626ef6edaa546c
         | 4 => 0x350a39067390d8495944e5813c92d26ec0cd202ea6eeb
         | 5 => 0x4f6606aeb81cf71c3c35629a689d51caf06d1fdabd2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x89f427fd895eb386c3e392768804dcc2c43c1768bc86905a44b9
         | 1 => 0x1298a8aa939000c530a5fa0743f188185a8fa0a8a47e342d45c
         | 2 => 0x226e97f72dc2f4cc26332acb6d31ac0809a3e0e959f5e82b8
         | 3 => 0x392c515613a4352bcc2e83e4294f30ec5803350a94547ed
         | 4 => 0x575265ba901f27fa68cdcb232613af48ec225039881ac
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x120661b59fff647f815fde09d9881e92847dab7adcec7f8a76d04
         | 1 => 0x22f1ae31b782ac6b149d5cf26bd6325fb0b01a1d01e8ce88991
         | 2 => 0x3befe50fd24fbd0275b35861c797a2fa508c78896e5098f65
         | 3 => 0x5de72011a230114b49aa9c7115bc595716317ec7a966bf1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x22366dd8e98c8bfcab853d2e1dcc37f27a6ddc77c0fd4302cb43f
         | 1 => 0x3d357bc042dfc6f8b05db2334ef2289315ad22006c12307b37a
         | 2 => 0x62ee528f46bddcb48a7bc86451cf23f054426539261b8d8a5
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3ccbdefabead12ad4b43734ac5325cc43cb2733299a6572f34d56
         | 1 => 0x66156095ab717d68c74587f688f729f3d00ad610550f71cbffa
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x70c0861afffe2f086eca1326ecd9e1c5a57fb5cfd9f9596
         | 3 => 0xf51f5bf56332479ca3702a5a2bc9418700d47f92065d1b
         | 4 => 0x965c07ff00fd93b69c79498ab4157f237819900a90893
         | 5 => 0x2fee4a4d785fea2810b1f9bfdea788325d13d2c8ea39
         | 6 => 0x9effc67d83688ade9ab80629d2b04de38e6d27f603
         | 7 => 0x1822b7c55e6bf399bee21f7d271955569a1307c65
         | 8 => 0x2f527c6859e8a5ff54c5a0a5dab51bb5f657d8a
         | 9 => 0x4feb6ae54a5a9e0854de4eadc032fe9929bd0
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xb34852c009579e18257e20a27eb394c7e36b3dffade153a3c48
         | 1 => 0x2d03dd2953418438ec00edbd1a18f532bb0703b1d0c53414873
         | 2 => 0x1624b24ea678be65593fe724ea9752964ce5b41cbde8485d45
         | 3 => 0x55fda4283a4dce919d5d9a3bc5ea00f6d96f376d55b63706
         | 4 => 0xed43fe0dfdee2738e1fa431a7efaaf4f7af289e5340381
         | 5 => 0x20bf4894b7b3ffa1e735ff81362be8d705c9ca1030ca8
         | 6 => 0x3d366db7ff0312c5a870f0fafbcb0cf24752e1917a7
         | 7 => 0x64df1ad63555d2029bcc5f0d76b9c8ad01e8ec0f3
         | 8 => 0x97127448c6bfebb34d30c71a614fee411601fcb
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x92bbfc474917e06551324831c4dab91bb4c964d0b80d33a66461a
         | 1 => 0x3024057305b19a9d1b5ec74179a7ef47b1655758c12160367619
         | 2 => 0x9b79c0ac97471e93f866fc9d2561c392eec366f2b83fa978a9
         | 3 => 0x179c15a211e991760a846f753f4fda2a76e0f292c47bf1b92
         | 4 => 0x2fb09fca4bd597bbeae2c2e911bba058a95ce446d5a7ce7
         | 5 => 0x5432f28da72038984f73af7a6a522b0cf9cac73f140fe
         | 6 => 0x85f96794e3ba8dd22fb5ca41c52fc658ffc11a275f4
         | 7 => 0xc46cae47a780b355295f6407e42ea980a2d0418d2
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x3be839785bd020120f2feac049fba17c83aaeab77ddc018564ae8b
         | 1 => 0xbdf920d8e8c383d03f3964a52ef9af8f5cd056c7a60e269ed780
         | 2 => 0x1c61b772839d7af23df6be797d8eda7be0a65d5d12283b78361
         | 3 => 0x38a569ee2a2ddcad47c5160ecd45dc89275ac845f226cb8b7
         | 4 => 0x636ece2114278e3bb533fc846382488754eee7e6d88c53a
         | 5 => 0x9e231d840bec8064c3d3e2a13eb19a48dc518d70b7970
         | 6 => 0xe8891acb3b529724de0398ea430540046227aa4ace8
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xc1a815e7612462de43b92dd8381c5b6a833f198dd211a80ba29e0a
         | 1 => 0x1e15acdb35318a777fe47e7a32129a7ea3b891b636ab7db66779a
         | 2 => 0x3d6524ac439f51a11d831332f4023c799cc427aa28a90654e27
         | 3 => 0x6d83efd461c42aab01f162901c43395dcde522ba1fa24fd17
         | 4 => 0xb0b0dad454cc3f57be8f4b730e25a328d00cbaa2652f83d
         | 5 => 0x1075ec37ccb199d83930468f98f8ba693213ffa48e96c6
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1d513d2d5e1240223dc2c7e16bd54d5f4f7b78cadad0bedcbd5d756
         | 1 => 0x3eb9938108c742f26cda371ea44ed0c276e4a6a411d8a145193cc
         | 2 => 0x736d4a3a9eccc2597ad9c31cf76a1cde8421dadcd83a49cbf34
         | 3 => 0xbeb20dda35b5b41956827d072186bf22c4c7a757c723c9fa8
         | 4 => 0x121fdc786e970ecbeacf4e23a459dfd5354a950d9076f8eb
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3ceba32a091d2a750696b5019ba42fdd3ea1e3f2c11cb0cf338b1dc
         | 1 => 0x75580bd3907e6ad4d949acdd13a777680687fc0c7b030008fe933
         | 2 => 0xc8386e6aa0c863af69c71b530739b2e01fc7cbd053a07e9ebc4
         | 3 => 0x13848d98706224fa154be8045b18a5e7922c89fb60bbd61bc6
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x731db70a4d45321d9c18b1679018b37aadc14af37ecb24aa8a5cf5d
         | 1 => 0xccd3a43dce98ae4241cca1b9cb1892403b49cfa75dec2ca5036dd
         | 2 => 0x14987367df226915798d0a141399111ef6aa66f599008692f6de
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xcbd60789590cde524298f9bbc7733825ec8ae241a70d2c2702aea56
         | 1 => 0x1549df5cdf021d0b4323d69a1812f3ea73c7001ee7770f5e875f1b
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x188e748014ecac10d2e065da76c6b930666e410d38666bf5e3
         | 3 => 0x3326cd96f0d63e4d2c42af585bfc76b5ef4fb551e2ecb1b3d
         | 4 => 0x1e9d0210adc3709d3f55fc70c6d8a64ff1e76902d283d38f
         | 5 => 0x98c3e291b08c7749830c856ab248bd3e1840d8274640cd
         | 6 => 0x1efcf8a2f3aed6cef484c58560e0d6c88212377765b33
         | 7 => 0x49aa0e278611c27246b94bc38709996585a56c7b745
         | 8 => 0x8d972d285c2d11798082a29b6962207298b6f39a1
         | 9 => 0xead72d7039a8f04cfe9e53730f911916c8392cf
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2712b0c48cac24861c8d02a0927fb2556cda4d788035e27cb86893
         | 1 => 0x97a6b74bc6c75a3afe28c242dd0237d4aea8579a226334b0cb549
         | 2 => 0x48842406bb084a8f036ce87b9dd1b514d3fe839750e13b904296
         | 3 => 0x1133e22be5f4926e5da26b2f27d22483cca142d583d186d0e3b
         | 4 => 0x2e85ac63f47b5a0b6d8076eec451b859519df3d78efe4c4b4
         | 5 => 0x64d750872520fddd5bfc281225bfbba901b63bdd3666938
         | 6 => 0xb92da6801806f770e555bc75dc416881d37083485fb9f
         | 7 => 0x12c11d1dbb03ae8a17a1918ac3891019f332e48350cf
         | 8 => 0x1ba6237938d18dc4a3e4537b4d06cb181d9b927155
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1ed07672b3947d5849b0f42d26d2bbea0978b512ae3306591a1b3ecf
         | 1 => 0x9da0fce28f4c0b3c4b6249f9ff9cb8f5e13285735c8dc38306d9e0
         | 2 => 0x1f20774e1ea335fb43a3a54e2e766e9343f3b66397a916430fade
         | 3 => 0x4a2175c0f15d83a8e2a24e65c8be7675d668e88a8008977f4f4
         | 4 => 0x9309f066b1da05b2d1a2738a8428ec65a21a888481034c128
         | 5 => 0xff401f0ba1d58410bde406741d8dd6b74266935f01b9934
         | 6 => 0x18fb66c1cbffca56cc293fcf5ce38ddd8e415b01ac7182
         | 7 => 0x2413fdbba8f4523cc85476c5a46f26f58046bab03936
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xc53236ebbba17da495cc7410fb5e9c7718478aa56f4c7c6315240eb6
         | 1 => 0x263a044caaf7e6956dfbc0f151d13195b752074e20eecb0dbfdd65e
         | 2 => 0x5991ca78c63914a92e7ca9fa17b1c31225bd5e96c1e0cd056da15
         | 3 => 0xaf879f626bd90beb02cdee81aa8fb47efeb7e1e03a6484409f2
         | 4 => 0x12ef5e007f89bf30c4a5d0829ede6a0ca8950de00bc8d836ba
         | 5 => 0x1da4561beff52329212778d514e39b6f9b29dd6f86f4c726
         | 6 => 0x2af0d64b5e5f5ffb0067b4e709e2b2b38901f809d03445
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x273c4ca626a1651351d6b35c1a6d9f116c00f2a113189e0827547c1f4
         | 1 => 0x5f97f5fec399ad686af98559f67e1dcff1613fdc632b6b09ebd224b
         | 2 => 0xbf8245ad0620b90fc52c6a2a4213b80b9731a356fb961422ada0c
         | 3 => 0x14fd08bd8ba503087793572100056b4e1ddf5d43255f51912bea
         | 4 => 0x2153c2781c2402fd36f656e4c77a90809ad5e754438e6ee4f3
         | 5 => 0x30efb945462ec2f9962c757310f5a34b3ea7138dcb3b7e21
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x5dd92c7fcb22ff5ae6a118febe536bbe68c34d77050c479dc35aac02a
         | 1 => 0xc51bc8fd69094bb60dda16a9746c0001e3b04cbc1ccf4c192a8a6f7
         | 2 => 0x1647a168e0e3401d3eda4b8c893ec619c394172430be2e15591a8d
         | 3 => 0x243757ed0b4afa8bae2943b44b0332788fb4222bb13f289efe89
         | 4 => 0x363e2d0256014239f91aec945a45a200afe560f0b7defbd9b5
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xc0e5729955522d4bc5d080c221a62f088c7894a9038bb7625ebbc2387
         | 1 => 0x16d244729a952067e7b4462569cf4adeac36bb95fbe57379479d767a
         | 2 => 0x264d990df9ae92261b0c1277758e54f887d285b649c2ff56537033
         | 3 => 0x3ad2cab2ad11b4a795300f366c2baa2f9232a11c09665dd6c491
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x168f0b7596f7eafa4d79eb6e5fbe4ec8043af805a153fe723e691309c8
         | 1 => 0x277afaae51ffbae5f23c261027784cb44db563f92cbe5f88e2dfb1c2
         | 2 => 0x3e86546ab1415045e631f7577443023ac3c65aadce6928f7354b63
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x279612793fa22e4955768425bad53d343b02e3e5001b3bebe860aa3971
         | 1 => 0x411c75d42388503e8466c9670728f0a59aa9d375848b02c87b36dd35
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x68b843ceca04c618e582e5856758238fb382fd09c5c65a02b34e
        | 3 => 0xa3edcb11807f28763b18ebd1b5d4c9d5e70ac17d273a644e488
        | 4 => 0x54c0bd6a54b437c4ac5a3d1a9ec6efeba8871e4aff0de41f32
        | 5 => 0x17ac3e00d42951205a6d1435a8fcaadf783c8ebdde7d4ffa2
        | 6 => 0x46076767cc690df4142c740ccb4707c386d32cd64d24fc1
        | 7 => 0x9af49a994f848ae7f5c46cf8a8b59657c448d371125a4
        | 8 => 0x11b0a015e177ff9feada2d9248f294df5ce16220fd1c
        | 9 => 0x1c3b3a3b7a3a59625120c28ac24513616d5558f524
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0xc9ad082d93df92ddc986fc6bf6799f45bab208eefa2d9ca23e45f2f1
        | 1 => 0x208792810e0e5c910a7ef3997322768966acad98e6c052be26167770
        | 2 => 0xce8759179b4e3603d1797576b3e006658f2bfc434a524bf5803074
        | 3 => 0x2b80e3494fcb2a229043c62acb57d3e5c10ef9bfb8cb4fee8244b
        | 4 => 0x6bee8eb4da6e39f58722d89f37ae0f62392e2d8f3fd1fc256e7
        | 5 => 0xdaf007b2bd2e54029cbcf8dcd693bd9fde5cbd8296c466095
        | 6 => 0x17d97c71511c76cfb729d7ba8b7046871c1a397b6f9c4da3
        | 7 => 0x2517b861e63db4851bd880077a7ef743ba50bc86b153bd
        | 8 => 0x34dc709c53bc913abc03d63b4f49ab1083546bf21f1d
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x677f9bc0b27531c9801022ef35603f3cbdbe7e1d334ee12c5e46e55a04
        | 1 => 0x1c10f6275a4a77e6a5327535b97b6cc9941b8551250d800892cc3b5e4
        | 2 => 0x4f05c633c050d82151bb2ca9b7125b8e192e915095710f3e6ffa061
        | 3 => 0xac89d25a7f428c3d082a42d784a75d7d9c988b52f641eb9a2b190
        | 4 => 0x140c0dab718c9456cb1b93c69471d55f8238aad9307f8721bd2f
        | 5 => 0x211a92057084e29e4715091b83dc56cfcc10f7d4172a9135c3
        | 6 => 0x31ccf4e5c125219263b73f1587182bfdb52d6d1433a31587
        | 7 => 0x458a7e6799761b82b7e612d12357dcd55eacb82df1d94a
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x2454cc59bd0b58b62d8b39927e19c401e17a83981e3b4fc03f89fba5fce
        | 1 => 0x63ad7e2718674ac75b24273e7e2a3339cb66ffda78e3a0d38d47c2742
        | 2 => 0xd520745c4cf40fcf90df487068d98c0b6493509a3d4038fe33a2561
        | 3 => 0x185b73eedc5188876262ad322b461545670d21a3557c273521bb43
        | 4 => 0x27e14e152f9d3452c5748b9eb42f3e624299ba5e1c21fbf4877b
        | 5 => 0x3be081663770ae42edea0dd47510e078135267590ac67b2c4b
        | 6 => 0x53c82231ea8381b374d9be0ce3be68ab0fcdf19560304d88
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6a6d5b4501c64b00c9c5a1ae5526895300ebfa33294367087c996b6e101
        | 1 => 0xead65827dd537234de1adc7c7b7db43792b499d7bda2350795d16f076
        | 2 => 0x1b40fb5975a6cb03953fd955a0248cede34cae39b1cf2bf1fb1e9136
        | 3 => 0x2d17a188ed10649ac8d85d4cfd9aa060a9380a1ef451beba77856d
        | 4 => 0x44706ef9dd2adbb60de2a32bfeef1405d1d8c85e855020e75837
        | 5 => 0x60ddd34080f2f8e508c6d2e74558b5a234f478d63e5b10517f
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xef8ca7ec43a2e3aaba638b321bdd950b601967011257647ed65a455b5fa
        | 1 => 0x1cefa13e865ed17e1db00723e0001d703a92bf425ad18ad720c2a7398f
        | 2 => 0x310d769623fd0019c0e00fdb6c16c64f958863a2e6e6b817d24429cf
        | 3 => 0x4bd52a0aec884ce191b59a5366f038b0788fc7c6f51d34d373211f
        | 4 => 0x6d2307d9b3ba7bb6b0f95927af4691ec5312a8b6433b8dd826f5
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1d56aa8288e4b7fc13c25a11232385bb81a06795f00a1ec1df08879ddca5
        | 1 => 0x33b5bf41eaf4bcfee7cca4c72a002bbbd96b29b1c4e5c9874db2bcd329
        | 2 => 0x520cd002ee510b2d70afb6b47c5a67760053e0961c50caf106622d64
        | 3 => 0x788dce229362ffad15acf84d77da73a790d56f3088ab07fad9940f
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x34c9bd3704484bc81b6eab873208801374891d3da899cdf699e0e25855a3
        | 1 => 0x56d0b08d69955cb974e542facd400b9c0b59d1d63078f505498a6ce01b
        | 2 => 0x82dba0f244bf853e34611763e7d19a3c91623e6a8d13d6490c85d8af
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x599f02fda83a0914d8062aec4d68377170fea2c07d78ddb095f24929e3ec
        | 1 => 0x8b8d3e312a21b2243d84c3564c45f630f8eb1ad8b343ccff785c91a18c
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf9_16 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad9_16 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf9_16 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf9_16 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf9_16 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf9_16 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf9_16 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf9_16 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf9_16 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf9_16 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf9_16 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf9_16 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf9_16 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf9_16 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf9_16 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf9_16 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf9_16 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf9_16 8 15 16
def radBank9_16 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad9_16 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank9_16.get ((j * 9 + k) * 32 + m) else 0
def quota9_16 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,529655,505041966), (1,5225227789,23231930436), (2,324937,419796)]
 | 1 => [(0,529655,505041966), (1,5225227789,23231930436), (2,324937,419796)]
 | 2 => [(0,529655,505041966), (1,5225227789,23231930436), (2,324937,419796)]
 | 3 => [(0,529655,505041966), (1,5225227789,23231930436), (2,324937,419796)]
 | 4 => [(0,107051,2158299), (1,90428197,99281754), (2,71,1794)]
 | 5 => [(0,107051,2158299), (1,90428197,99281754), (2,71,1794)]
 | 6 => [(0,10622,18447), (1,7825,18447)]
 | 7 => [(0,10622,18447), (1,7825,18447)]
 | 8 => [(0,38,43), (1,5,43)]
 | 9 => [(0,38,43), (1,5,43)]
 | _ => [(0, 1, 1)]
def scalar0_9_16 : ℕ → ℕ
 | 9 => 0x36632eadb9d13be362ec469b2bcb33e1433a
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_9_16 : PairBank := eval%
 buildGuardBank 9 9 stateBankCell gBankQ9 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_9_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_9_16 : PairBank := eval%
 buildStepBankFast 9 16 9 7 rad9_16 quota9_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_9_16
def bankAt9_16 : ℕ → PairBank
 | 0 => bank0_9_16 | 1 => bank1_9_16 | 2 => bank2_9_16 | 3 => bank3_9_16
 | 4 => bank4_9_16 | 5 => bank5_9_16 | 6 => bank6_9_16 | 7 => bank7_9_16
 | 8 => bank8_9_16 | 9 => bank9_9_16 | 10 => bank10_9_16 | _ => bank11_9_16
noncomputable section
def V9_16 : ChainDetailed.Page := pageOf 9 9 bankAt9_16
def Oe9_16 : ExactOffers := exactOffersOf 9 16 rad9_16 quota9_16 sharedEBank
def O9_16 : Offers := offersOf 9 16 rad9_16 quota9_16 sharedEBank
def G9_16 : Mix.State → ℕ → ℚ := guardOf 9 gBankQ9
end
end Uniform2754.ChainDetailed.Product.Cell9_16

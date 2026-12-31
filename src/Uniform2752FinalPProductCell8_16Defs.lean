import Uniform2752FinalPProductCellCommon
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ8Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell8_16
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ8
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank8
def rawRad8_16 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x1672f3d81952f0d3501b26563ec80857
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xaaeadb899d38c3eb1c31c8346aa08a0bb
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x5426346ead7c84cb83833e1153cb1a2a1e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1247edb8f2119634ccec92a647baf90cce4
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2e0b75907fe501db131e16e8374bb8b225a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x62208411e3464953682e3cc4843293452f0
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xbcd53c25e1f67cfde818a75df41c39baa2d
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1531de35a2b2cf8a088fbf076d21ed006cb1
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x7c1dcb234365d638e4bc96b8500292472b
         | 1 => 0x2b6ffebccd3f0758f2c425afdbca6bc97
         | 2 => 0x7a3a3c030b287fcbd4a9df6ccdeb35c
         | 3 => 0x8fa74cb4bc37aee8f1790e2c09497
         | 4 => 0x5dd6785ba39f7ed28cd193b5367
         | 5 => 0x2cbcdb7d2a6b5177053af2213
         | 6 => 0x11dfe0d66efde982c59a420
         | 7 => 0x6676213c73c73101f717
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x38f3d7562b34cea32ede3953880dc2619788
         | 1 => 0x6a97ee9c0c3e3f133811b628381d57f2a9
         | 2 => 0x66112c657119f5c3b751791b481d5cc8
         | 3 => 0x4af522489c878815088d9898225589
         | 4 => 0x28c4c885748aa8158a659e13db4b
         | 5 => 0x11d3278faca5caf59b282c3bb1
         | 6 => 0x6c9552b28088a320c98dda9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1728798e66125b96d66a7d144a0bb1b11fc3d
         | 1 => 0x1c0681eb5c996006d656dd99a2eabfd411c
         | 2 => 0x155671249f964967e1eeccdcaba79f131
         | 3 => 0xd3d1da36dd7fbb660dd17888e4e55e
         | 4 => 0x695ac3a9518ad1252a5c2039c1c7
         | 5 => 0x2bf05b2d1c34116b409788963b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x4b5063bd64169582b699aef79b8cb7c316e7e
         | 1 => 0x47aa7e3b08ee93e6eaaf5cd896bbcafa14b
         | 2 => 0x2feb91211feabe75b1ac7ce0522e73f39
         | 3 => 0x1adc9fbe3b09e7c521cb59d6f1cc865
         | 4 => 0xc9224c7196905f7d63fd66e5ea77
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xb7995ddbc6f2d0cfeec84aee47871fd7fdc25
         | 1 => 0x94ea3143865ef2fc81855309ec30677b629
         | 2 => 0x5ac4121f8acd100621101c192ce274e8e
         | 3 => 0x2f416e0416d12b1612cd4b638c33e3a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x17fce03a0b9b457a4e616d5464f3b3442ee995
         | 1 => 0x1148979c3970ad3cfb3c076c41132b4bb337
         | 2 => 0x9cb0adc5edb7a446ff64573c1b834914a
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2d94a48c56bc1fdb5916fafbb5bfd74267b591
         | 1 => 0x1de7e745d7e311604c41b4d19382bdd4773f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x51216a9f1298ea97836827ef5d7bc9e24d827a
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x94672168d4cf4aab432b9cdf26062a86
         | 3 => 0x14c527379cee2d26d05e54e26c2ffcdf
         | 4 => 0xd2399b37d0f6230e7a3cc6c30ff40b
         | 5 => 0x449cdfbec9b5e3370f9f560863289
         | 6 => 0xe831796ea77116ad2b0a25e38d8
         | 7 => 0x23db89f0278556a86d21a5b695
         | 8 => 0x47577c5596ace912d133c6aa
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xcca8fadd6eee0c0504095c51b76118bd763f
         | 1 => 0x39fc12b5daa035080b05171092358d8f9033
         | 2 => 0x1e6e0b9a2e189faf5aaeb9f57f06e86b727
         | 3 => 0x79cdf50a51582e6857a2a30cdf037a551
         | 4 => 0x1574ef7999d56430edeb1f2560691608
         | 5 => 0x3033245dde354ed9c795bc2791ecc7
         | 6 => 0x5b6bb6d455139ef11eb5b622d307
         | 7 => 0x98939d7200a67fa1038fa7f483
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xbce541cf4aa855de9f21f685419d2d8df6adc0
         | 1 => 0x41e2d01980dc010d7e431fdc7c515fbb5e7d3
         | 2 => 0xdba7b53e9bdc840eedfbf0010a8920eb120
         | 3 => 0x221b08c3dd60429d9819aef6290da59b9f
         | 4 => 0x46185a7a44caf9a099d85dfb1e9eb07e
         | 5 => 0x7d8ce7961eb0d6776e2a609823ecd5
         | 6 => 0xca45d395f1d4791ca12668f6d79a
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x51ad6ae8bde4a698ef33f5254d7ef09ec4265d3
         | 1 => 0x10ba750dad2ec7be49ba83057ad0ed06d6ec03
         | 2 => 0x28e33957486caba2baecc019072651525a4f
         | 3 => 0x53094cfaa2b076ed493b984fa08f31e1ed
         | 4 => 0x93de0a731ff9608dc54db176bbdf1862
         | 5 => 0xee196ab01f191a44bf519810d21c93
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x10f453907bb3d85dd9f64d84198be79a19725afe
         | 1 => 0x2b22053959a8d6e3d56ee68cf731e247f3a4f0
         | 2 => 0x599bc0c1f8e57e1cb0ccf39d5c339bd0ad0a
         | 3 => 0xa236eb4aaba01da00ef2acf0a8676d69b4
         | 4 => 0x1090a5371d8b113bc463cb3755b9782a0
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x29c493cf3710e112126f284b89201d247c988c50
         | 1 => 0x5b0bbd52996f936ecfa468e0ab7b2427270308
         | 2 => 0xaa20c0a06cd65bf8490f487bb5a985e8fab8
         | 3 => 0x11cc3d582d7dd86bfff75c39c8e66ac67e2
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x57df3eebbee23840ca72cb0b8b2d83837e509893
         | 1 => 0xabfb6d5489c4b32fb23aabadc30df7b57e04d5
         | 2 => 0x12978fc4eae65fb1040914a9084f0291c710f
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xa7b1a3e2f6ea84e48a9c5b0d888c0e755d912b7a
         | 1 => 0x12ea3360936f38df4b60be538f9b0dd192e8387
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x12b6ca582d9990b6dbfad630684acb07b712fb95b
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x22f50ceb250ed82c165acf87a6d5bd820f1
         | 3 => 0x4e1b18bffe6625410d6e150896e26e966b
         | 4 => 0x3163124c9a20cee8b2b5f42c276d78814
         | 5 => 0x101e7119f84fd30a36c9470a6b876771
         | 6 => 0x368e039f87ac46b641400a96c82227
         | 7 => 0x86d2952a54232d106f44a955e362
         | 8 => 0x10c4a8e766638d2f2a5d0b8e506
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x30358394cced5931f44134b350d10e35beb9da8
         | 1 => 0xda2a5c38fffad2cfa2dfde1976821184ecd74d
         | 2 => 0x726229faca8e3c4351d7504e956922f38fbed
         | 3 => 0x1c9d4e79a5c2d3d5174e4eb5e43317fc0e38
         | 4 => 0x50a8b55b4ad25b9728d42864dfb4ca68d9
         | 5 => 0xb5372c8209ffc39452ad5f599f268dc1
         | 6 => 0x157c44c2db05841add815599bf5ce49
         | 7 => 0x23dd1e6b3931025913c5581fa9d62
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2c69cb7e37666a7de9bca6e18ae75c39cdffd6519
         | 1 => 0xf7aaa8b93f588b05c5af133a0267c60ab2997dc
         | 2 => 0x3399fc0c24ed20b6ca691eb53b49de7d872543
         | 3 => 0x8034ec74fff78ae38949f166e79caf2e41af
         | 4 => 0x10788586074765789513db8eb0818251bfd
         | 5 => 0x1d8186056830dd7f71a1fb5dfd6b5452b
         | 6 => 0x2f8b33a2e041d4d5deeee8b44c85e8d
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x133116f4b60eb67840477a92e8ce22f56ea8e269c3
         | 1 => 0x3ee0bd5ae48c814d984d021701ae6e21cd0b4b4b
         | 2 => 0x99b24776d174bed08775148999284b21212571
         | 3 => 0x1382ca48a52d3d8b0da2fe3918c5c03cf8045
         | 4 => 0x22bfc9aa51e85f8546528447fa31b5753bc
         | 5 => 0x37f646de0b0e1dac8701d06dd9d272e72
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3fbb4531ffd93065ec25590eefd654198b1379a66c
         | 1 => 0xa221f6cffb90f87944d8019397f8880e07caf30f
         | 2 => 0x150dd9b54ca8f13e38ea5ab44dc555b44277410
         | 3 => 0x261e62cae2d6ea589381319a679718b47fa46
         | 4 => 0x3e4a64a0817e097a708497cbdcaaf05be16
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x9d00eacb06fdf578d0595af12d36138fcbb814a2f4
         | 1 => 0x15641434dbdd2da05bbc2864e15fe44733bfd92e5
         | 2 => 0x27f9d718ec361d7650e5feea058e8f813b0a95d
         | 3 => 0x42ec17494b6ff51c721f4a521e0e3f0e10ca2
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x14a517666f0787dea5bf4c0c94fbe105d8ef1312121
         | 1 => 0x2868d4155a0907e3dd33c39bc563eea3e0b7f0627
         | 2 => 0x45e77cc383fbb163b42f46480e4bbf700840ade
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x276687181b898d282566d4f482678a9c5a4e8a703c3
         | 1 => 0x471d2123e310ca00fecf95d4bf0be157b95618751
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x465b007ef25f12c45084a7b8035b24824e98d711128
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x83c4bdb8b2944883835966e3e06cfc6f34eb6
         | 3 => 0x1265ebd9caa8f6bfcb137b102836fdb84ca84
         | 4 => 0xba208d16c79dfe5a5562bfba4aebd43e653
         | 5 => 0x3cbf86d3bee7216cf0a265d233b32ffd91
         | 6 => 0xcd9ad51b462f412e62205f3f9f92edcb
         | 7 => 0x1fc1f694512b2bcc3eb63088a17762b
         | 8 => 0x3f327a34a37ee64003e8fe99ba0cf
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xb5b85df8674d91d0a6501e5a715330a4685ff27c5
         | 1 => 0x336439f49f9220be31b885880ae617ce208c64ad7
         | 2 => 0x1af155934b1c7152a6be7a5d0487ecd96241c0f9
         | 3 => 0x6bd73659d4672c86ef18b19927af3008b72edb
         | 4 => 0x12ffc439f17ec8541b265d6a6449178834d06
         | 5 => 0x2aaf75fa6bd3beac98db43dee2e17725777
         | 6 => 0x50f9a9c2de4e9804185bae31cb73eead7
         | 7 => 0x872a92064b88e01ffe7d94e128e235b
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xa7644589a79e9ff2234dfa455f31a8e087eee529ec6
         | 1 => 0x3a5659a6e4a8f33007606b1f482f86c66f14520106
         | 2 => 0xc2790d5343d882a1761f961ec4704ac68a889697
         | 3 => 0x1e32e7ffc1f97bb1da4e70a9d4371a0065c405e
         | 4 => 0x3e133efa9cd3d405ad43c7db5368aedf3f430
         | 5 => 0x6f3408061b28da1968add1518d90b8ed803
         | 6 => 0xb32fc448bc94d3d2fb120966c4296ee5e
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x48546fba6680d3a72e546497105251c45a3e6f4c684c
         | 1 => 0xecf88738d97d4639b5475e4b42551dc1cc9b1c4f8e
         | 2 => 0x2433ec469c46058806640a2a6a9e79b9e81408e9d
         | 3 => 0x498856bc8c3607170974adae743aa21857b002f
         | 4 => 0x82f6b71cab960a13041a1dba772fec2a52afc
         | 5 => 0xd2e9d06cddd0ec94b387e80d6d7afebec41
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xf0305e24f82668bb3e171f8b11d33271034cb19c1ab4
         | 1 => 0x26309dc54bfe70c055c34784c5e1cbb33532a7b1c3c
         | 2 => 0x4f592cb18674409f4d3494e8e153688cb5e874562
         | 3 => 0x8fa991cb558f942130e91411e8c4b06128a8b69
         | 4 => 0xeac397feeb94aa56819bb606bacb9b2e49e48
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x24fb56cb95b36aca2ee293ff70f1b5ae2fc5499e0083f
         | 1 => 0x509e17d8ad9a94b22d1aeb9f9eb2becefdba2394e62
         | 2 => 0x96a952aa0f8f1443bda39840a90190ea49c457b95
         | 3 => 0xfc380e66318e2f6039097b4fe6179d3c58fba41
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x4dce47f368678369dd94a83545e381c5d6cf9db14cbf7
         | 1 => 0x984b7accee2021f27beca7ef2888110d8c054e8e9ff
         | 2 => 0x10774e5b7a20889154c2a30e2dcc5e05ec15df4ba6
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x947de8b88c3c8e5eacff0e02047f0d8e1abdba2ed7213
         | 1 => 0x10c039e6b341d0463a4a8c06d02acebacda063d9bb37
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x10927c8371c46a39f81f716b309382eb8618c1b5510428
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1f0b10ba00a9aa1581b7b580127cc9a2348ff886
         | 3 => 0x4559b90db57dcd70da3fb152e307ae919884a46
         | 4 => 0x2bd971b580df6e0fd67cb691e4006e3d2062f5
         | 5 => 0xe4fba1ae14a74ed36ec0579bec2f764dabff
         | 6 => 0x306fe35b53386335bc0ed0fc3c6ab48d088
         | 7 => 0x77b402ff6624fea7e41c623f3df30969d
         | 8 => 0xee33c3c7b9193705f82c09bbf4ccc76
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2acfafdc05f4f6420c264dd984a8c14797355026d2a1
         | 1 => 0xc1b777fdcc1f33db2854d031679d815d15507a6a5c1
         | 2 => 0x658ef291b2e63965a51448d9e5007a1075a777deac
         | 3 => 0x1967e5535bc8379422ea197dc051578c5a4769289
         | 4 => 0x479d3933707b4ea58fe65d0229282f25324098e
         | 5 => 0xa0e4d11c22d9c4b7a3de9807069640d443fdf
         | 6 => 0x13136e7c7ade203672b0d944b38d53d1792b
         | 7 => 0x1fd76a325d102e0176f2451d8d01de04b9
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x276f8a2adad4521dd745faa6a427c7899ce5654cad36bf
         | 1 => 0xdbe5d1f7ad83fa2eaf3122a5e2a09560f331337a4019
         | 2 => 0x2dd0b4a38a07c92b9b535ec442f87fe49fe081d4d6d
         | 3 => 0x71d47bafd43748f01ca460ac2322d48c5ab3d2457
         | 4 => 0xe9fad6de558d49b028d8769e1e22452bd35e3d8
         | 5 => 0x1a326cd508a5913591fb8c6c37e56db8ed549c
         | 6 => 0x2a3629304cb41f4be29d2c724b829ad769cc
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x110a43f4eba107e960dbdf90d628f8cebd3a4dc18908589
         | 1 => 0x37d3caf16ecce523d5cfb888f1f55229a85b675239a9d
         | 2 => 0x8876222a3564f9720263e017f229c6f08116573f45f
         | 3 => 0x1152ace42fc023788772e6716c1036d4448d7208c7
         | 4 => 0x1eda2c8337d3e46eaf8e309d46ca5c9e75f4c0fd
         | 5 => 0x31af921f51b84e6bad7eb809a5e3a928dcd27a
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3895e7f6ed994b621a08362c23d524fdd479db0506dcfa3
         | 1 => 0x8ff3b426543307b6c420688415a6f309eac2a79b6a050
         | 2 => 0x12b1709ce9a4c2c47dd849c5c452936782f6bdcb2f85
         | 3 => 0x21d80db19d5aa452d63f6b26e7d509411f73ed0b60
         | 4 => 0x374e07b65e236848016595b43eafbf77af136f39
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x8b660788a6344b03499f3a4f483945e283e5c26e17dc4c6
         | 1 => 0x12fe01c0bc11d2dcbd817ebdefac8913a029dbaefea35a
         | 2 => 0x237e34b2edf9b63c9a45d85ee9988f15ee90481033c1
         | 3 => 0x3b6acb8d8e01d6cf7835eb9273b905045f236ccef3
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x125472edebfbee69e6171602caa476ae126c1ec68c4dadc8
         | 1 => 0x23e0c3be9d0e7d1a0a378ba88bd33a3fb188e0efda5ffc
         | 2 => 0x3e109e2dc75196b6af3a5d94646611818f9d994b823c
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x22fb735bbd596224dc956840a580699d4034bb0e23c56470
         | 1 => 0x3f23921fb015204d9510e392645a2a858de30c7a534b84
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3e77400f26f93eb65512f95c0dd0f631236bc2aea8b36c79
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x7501af39451d7258258435fbb02ef6c732c6777ada
         | 3 => 0x1056d89790b1ebda43aa03a976893815293a0b7f0d
         | 4 => 0xa54609725b5f6417ab781d3d00f8463c29bafa87
         | 5 => 0x35ed292fbd0f406d7b765b334566d2b8d03bec7
         | 6 => 0xb671dbb3793d4d96531bde85179e63019c23b
         | 7 => 0x1c2aa1d3c9b39f46c983b8bdb3029b0d2151
         | 8 => 0x38051ab96097efdf02ae075a9c0187553e
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xa15d23a5d3710753fcef398ab4d76c94f6210ce1230cd3
         | 1 => 0x2da3919612bac4aa9089ab65a1d9eed3754ef446392174
         | 2 => 0x17ece69229add3403113fd6759df22572ee5c209bc7a0
         | 3 => 0x5fbcc6ac808e143dfb864d3ac8f312990c3b3b05bb0
         | 4 => 0x10dc6112996826b8e5395391e82a201f3835ba1ac6
         | 5 => 0x25ddb84e2b05a589c1939c2dafb8a2a04f25986e
         | 6 => 0x47ccd75b2fdad6b6b317508d602819cacae935
         | 7 => 0x77ca9f341278a7617af0be6a9def726e1816
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x94a7e22438aa961d7e2b6c5e2e840557fcef55d9d58d5e71
         | 1 => 0x33cdb8dec18c6df2eb4665f593f229627428a2bf64bbe89
         | 2 => 0xaca5ee5316aaddb492d22519ba7449fbabcd6ffaebbd6
         | 3 => 0x1accf3c84af275a57223b455e39eb3d64a3ef159c102
         | 4 => 0x371174a94407b42424b7320df29dccbc07819dd4c0
         | 5 => 0x629ba96a419353802acd46ba60d7f041d9d1b4be
         | 6 => 0x9ed147810eacb323a481ee22d6cf1c1826a71e
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x403aea08ec616230535703d1b661b89d77742f1201986ad90
         | 1 => 0xd263a7464ceae51069d230926cddd46693356b4c6a85980
         | 2 => 0x2021bad2952472526852176d5233131ddaa7bc958401d4
         | 3 => 0x413d46d1198abe1e1c03df65dbc690c7113d3d6021d9
         | 4 => 0x742536727f3d59642f99453052ada201121479390a
         | 5 => 0xbaf73faac2e5ed5e34e34c4dc0e3c19cca2134f9
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xd54278ac3401f3a56575d1730b8ebf8a1f8e8cda798a0b9e4
         | 1 => 0x21e62238cc25db3828c634b468cf3093d9f8cc4e49837d60
         | 2 => 0x46689b626751a2fbbbac5977289eebf298d935f15b60dd
         | 3 => 0x7f6d4a8df4fb7a5000226f7699ab837597b44324ce15
         | 4 => 0xd0250c7f822e431d70bd45827456933be707c51dfc
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x20d46939071b7181902a975df9025fd735cbaf45bda479f7a1
         | 1 => 0x478b6356f9c5ab811a0aa7b32fe145b5607175b11a80e6f3
         | 2 => 0x85a811f2b18f93e50d309e889d50c25ec51640a77cf48c
         | 3 => 0xdfa937e9d3a5ca85ed091fcbc5e306ce8150d2e9d2cb
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x450eb857c11ca8b60757801b64f788ea40866282b3274ad960
         | 1 => 0x872067432e4838d21c6920caba3b5e947a4d82420461a364
         | 2 => 0xe9ab0e49063d7a675af16bb7bbe0126bfe5716ff360ac6
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x83c54caba04190a8509f362f0519ec3fc2510b3375ae13ca8b
         | 1 => 0xedc03e96411cbcb51e9bcc256e457218cffb0f0618dacd9f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xeb4062761ac140c453a60dd9d6885e97aff7919e3f4839a251
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1b8fd8578683fc21db888d2003d71a86e314d158fcd4b
         | 3 => 0x3dad5991890fa9f231653c8fe2af2e78f3ae0c0b2183
         | 4 => 0x26d3f99a2a993ac25d3424e9aff3accd97c8eccbddc
         | 5 => 0xc978d4a040c0adb0eef9eaff58211c67790869a9f
         | 6 => 0x2a53e7445ecc921076f3586bfe1966ed85d30794
         | 7 => 0x67e569f075713ba73b29132fd93d8102dc4d9e
         | 8 => 0xcd7c8dffa1b88c5110f52ec93ca60cf1af2f
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x25f71a5aefdccf003d5bfdb3c4d5d4d6ca562f941ce0ee31b
         | 1 => 0xac36dbfb1287a195427fde4b686bedc437f214c35cd7d3fe
         | 2 => 0x5a107a224b70b4434de2e9d75c819e1a8b7c997790be2c8
         | 3 => 0x16628ff5a1ebe9ccc1dbdec49180e36f7264eb92356b7a
         | 4 => 0x3eb3356ff591f070c7a179cd103e9aeb978c836eb4e1
         | 5 => 0x8c09ba5b8f59c2b825faf68c0ee19dbd8903699642
         | 6 => 0x1082ee0cf1fe8a365b4a4187a15d589dba0772fa3
         | 7 => 0x1b6bc6140c4b764c8173f7cba98c61aee5bc1b3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x230ffa3790c2c6e372a47bc456eaa4dd8b1f56b30da793c6214
         | 1 => 0xc2f731ce58dacc02e47e457b75d599cb066faac60ddc8e10f
         | 2 => 0x2860ca462b86afb27c52ac530f50a2b7d01d5f60b42350eb
         | 3 => 0x63b0a7211cfde3cb8b10607dc6d81cf1fc547963962fb4
         | 4 => 0xcbbae51bc436a4a5790db51cbfe8735d607bad94a04b
         | 5 => 0x16b097555432d67ed53d25842978c778dd5b4491611
         | 6 => 0x246223be8a242f614f4ceec7ae3f7f686f4bbaeb3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xf1dff48a37e6817e4daa08f3f1a0ab135538671ea43601b40b9
         | 1 => 0x31451213b3a30f6be0be112e09027d02a097b533e8f22178b6
         | 2 => 0x77b35e6cfc6a326b46775a39d4efb925659a95053164b7e1
         | 3 => 0xf1b6a914e25d70e0c608c3f8c12d07fb6cda3e29e6f2a4
         | 4 => 0x1ac36f418925f0eea13bba3d592c6a2298d42e6757584
         | 5 => 0x2ae47fc194988b46232d713b13f601f44b243932c3e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3203db99459bb7abc62047f97fbbf2f3dbf88e2861bd05d6725e
         | 1 => 0x7e8784f37cf55ec9d8cae03ae0568921496f11f238bb15eb4b
         | 2 => 0x1055feaf9caa31ed824c483fb1c42cc46b1e3307a389288de
         | 3 => 0x1d6ab1c31610873736fcb93a5d2091c97daf05108b2430c
         | 4 => 0x2fd5686cd6269ff7f7fe419b1d55c70a5476091b045a4
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7ac5258911c25bb2048dbdaac050ee57c8484dec898f4a32de42
         | 1 => 0x10a2949b097bfb2d6991da9ac702361163d31497b0eddec95fd
         | 2 => 0x1eeb3cb12324e49e7b931247cbdb1c8309bc1bdd612492773
         | 3 => 0x337f9a128975cc23517bf7b4ad30d692df89d0cd66c0555
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x10170f1a6d894730f941d0a6862c17be1afb292e4dd99547d9405
         | 1 => 0x1f53cd58e61ca1d643b28be1ca42f13c3172b717a0861ec80ce
         | 2 => 0x35ea1c8921cc303948eb213c93ea8ba389792ce93e14bf8f9
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1e9d47ec91d5cdfffde7ac98ed75b74fcef5a30a41cb284b02cf0
         | 1 => 0x36f99f5e0c02b8821dfe4682770fa876d590f61697e999bf4c5
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x368343fb36478c6ba03274d0c89dacee1663d7bb9b7305d62727e
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x631c94018ce1e59080171d006e39e1631c494129992a59b
         | 3 => 0xdf8ee466719f26ee268c226e42c0ad4c18b3ff08ed4efa
         | 4 => 0x8ad67847a14e764b0722cbee10f861590795a1d3ade94
         | 5 => 0x2c8f7c18090629edb6df7ae230a05ed9bae6b83fb00a
         | 6 => 0x949b3acb06644479e67cfffa6e01cb32a595785a0f
         | 7 => 0x16a71f6d5b178896ea94352e469215c8dc46902e6
         | 8 => 0x2c90163c8cbfe7a1e667a5dca909b1e62ceffbf
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x9cd81b7c5d22351cc6ca32c114d14742e1333a42424b9acc968
         | 1 => 0x28bf9dde2a4d2a48408b1e182f0c9c0eab575fd85376e1fc66d
         | 2 => 0x1467b2783d72a43dea296309a9d07bcd03ce994e336eecb4a9
         | 3 => 0x4fda5832b930819d535d4626d08d3db95d8b157a172c278f
         | 4 => 0xdd6f56c2fa3b51a2c200d2f26bc55a005f1e0973328d6d
         | 5 => 0x1eae6c3fec74ae8d740c23bcd5db5cd57b9e894fb14ee
         | 6 => 0x39891cdf3f7e384b9c708397f0d97b58a573573276c
         | 7 => 0x5f119818344c92034f2e1877d06fa0ed8a75aacab
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x8520332eb01f3306ae1b961233f9e9a02052620c485ef4e5ab008
         | 1 => 0x2c5ab4324367d6fdbbcc04997cecdc56a6487361f740bb434957
         | 2 => 0x90593bf7422767ff566afd06d86cc30f89afe6074befacfe05
         | 3 => 0x1607d5fda2a06e54abfc6b74ff478217494420df99bd52bdf
         | 4 => 0x2cab6aabc2f3458214fcd84bd8beeeafcaa3e8bb79925e9
         | 5 => 0x4f1c405ebcfea9b5482db37d10aeeea0b1d00861e8c5b
         | 6 => 0x7e34de24ffc7875e6ca41e045540ec8d4ea6e63bed8
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x37087374b95fb22dc36a957b8deb96d14396a473b986028d50fdbf
         | 1 => 0xb015c8d8154e94b4e88b81457686f343eb60321c7181097f26aa
         | 2 => 0x1a7382bf064b70928a67c50470310c4ffe185b0c4db6fbc11c8
         | 3 => 0x350145ffea9feee4bb043a3ee3417957d73471e97628d11eb
         | 4 => 0x5d56c0d81864d8f504a77795fc134353155e451b30ad39f
         | 5 => 0x94d7b962e0ca608a85ac232b2c7c10abb5ebb19beb965
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb3022e15fdaa51085903a92cf8ed2de4b320818baca4c543954d5a
         | 1 => 0x1bfcc06b819201c3fc143ed5428d5cf02274decbee42f2917bb05
         | 2 => 0x395e17a2fd9175ee05cb8724d98de76ea2cfce47996e0b44e5d
         | 3 => 0x66ae8e9efe4929a0747021adf07837e2b8428beb83a6fd359
         | 4 => 0xa621f2a89ed907a675dbb752f1b09ab47bfad64cbea5c79
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1b3571308de8d1c96d612e3d570f9676362bd27635e722f69801a08
         | 1 => 0x3a821a2e4a5ae06af42e65635df598ae7d3241cc8be1560528bcd
         | 2 => 0x6c129793de5b542e330bacf6bb85672e72e5fbbacc57fb2b785
         | 3 => 0xb316176086d2362d593c99469cfcd9eaa165426b9dbc3a042
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x38b4ff2099972978a31438099ccd1b4ff00203e4d858602dc0da793
         | 1 => 0x6db09fe0124e3fe8924759df39ba3d4650b7df44c844661e91c6d
         | 2 => 0xbbc76d1770789366e6c55dc2866139de7b6bfd23b8f74cf20c6
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x6b68a4c7655edf0c6e70229d01710fc4deebf102ffc254eaa057b2f
         | 1 => 0xbfcfd37f963d264a1a8a8cd7d375c1f4d64b1ad21069beaeb0559
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xbe911522c3c51e8e3fc8e11da10b2d7558855ec4972a68ba1c7fc89
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x167877acae66bea9047e0b4c9b08583a252b5b7b273d3caa29
         | 3 => 0x30a5c598de00095ac9daa95ba11da4abeca89040115cd6956
         | 4 => 0x1d78c5895800636eaf3f975581272e53c7f7f081c5f079b6
         | 5 => 0x93ec0d00c33f84a3ac5bbae51af344f7bc818dcbe1565a
         | 6 => 0x1e212590b86eca7041077aa25c12ba4a6e2aca38ce041
         | 7 => 0x47d5044ea0fa39102e3463ae84851b6ec9ec849b3a1
         | 8 => 0x8a5d952f7f1e067c763a0eda403baf3c0e945e70f
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2399ab589a74229e141ec11cc8f0ad471dc8af1a74d694d20e470e
         | 1 => 0x8f102688d77e46d021b78e3ddb531e084b7d6de370d3dd5bdeffe
         | 2 => 0x45aec2ac3d9f8c00effba0393efa1f94830f25e06a98226012f2
         | 3 => 0x10a4673f3423a95f6fecfbe93a41979eb6ce9ea9fb0c8ed55af
         | 4 => 0x2d2e65fb0bfe2dcd054192c46c363a21364ab545ab3a1c43b
         | 5 => 0x62358978fad0b1cad9f5103620b69675febab1bc8a73255
         | 6 => 0xb4bc618518057f19ac23b4b258ef7034a30c5dfd7830d
         | 7 => 0x12560507911e56a655e8470e202888b1d861561d1a2f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1d23b8ef6b1b4062ed794ab17f4c00a35ac01b0a8d5b1c8ee25f4fdc
         | 1 => 0x976e9c8e4e6eebd986502ba8ef18962b5c14df5af7e9582e9f864b
         | 2 => 0x1e1b9d574c13759a6984f6f7cdecc9cc476504f8af9edde71b9d1
         | 3 => 0x47fc483a9e2aab9f78ecdb8e0cc3b81e5eed16f803caecea313
         | 4 => 0x8f2c39fd9d11d6f437db305223dad419d02f5d58ce14dbf53
         | 5 => 0xf90eeb7274c6f941885dcf87727530429b74bce6fc23b88
         | 6 => 0x186ac07412dff809d1a69da715f8762aeb1f2c65e96b48
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xbcde944d5fce811165766016cb45d11a6eeaa2975fd9b59534def3d1
         | 1 => 0x24ebd44b72e639960d688739dcd742218ec856859f02dffdbb18d35
         | 2 => 0x56e57cc1ecece55d17ea9f1fba5ab73a84bc361061be1a8bc7294
         | 3 => 0xaacabce7926f7013a15d769cee200b3df2eb837016c2e1e35d3
         | 4 => 0x1276dfe125cc038b55b8b092251ab8b943172d96ea56685a24
         | 5 => 0x1cf4a454a21f9fac01a5a9989e04d50d19c4170f2a936ff5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x25cbfa886330ca51876be919044c43ef16de27b3145fa00f49755b275
         | 1 => 0x5c9a6be8c153eedb9cd0c64cfca8e7020a2695ddc6bf8963d9e5ab5
         | 2 => 0xba25ca1b31257e70f49a8585b3f0ae0f6dead01b460702fcc5ffd
         | 3 => 0x147339cb0f3d22bffc95e3b1f70d065993b140982422d1105a42
         | 4 => 0x2088891fe4c1a4753070891e55066c7d42e00a6fbfe58c448f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x5ab873f79d96d86ff820d9fbff89d79da9a4a1f58b370f881ba26d8f0
         | 1 => 0xbf554c3764aad61edd7af88ddffaf41af6a7efa83765da9ebfd7b58
         | 2 => 0x15afd72e1474d9d896124c7da01c914de7abeffda0a12f5fe2f07c
         | 3 => 0x23534a68e00a766855acebab424413632a078ba5545eb9538b75
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xbaeafc23dc0e49b279a3b219c8135e5b82b12b19bddd177cf92e6e4c9
         | 1 => 0x162ff9df9116248396fd0291c97532da728d35130bcc7186f9c8c2f8
         | 2 => 0x2553990a801d862b9b2a3086f45eb155ef7ba60cdf0e0e9c1f4239
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x15e6589eaf8acee7a68579038cb43caf6b7d7f7aee83f59766eba1ad74
         | 1 => 0x266ebde6bffccdfa31f4a987913fc4096d0f78ff5ef08d0d813db351
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x267c91533899743ee7bd7fed7fe7616cc86a15b30d17de145ddf1eb4ae
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x66257cfa77849b2eb9349ac239c0788a3efa7251d53a928712e9
        | 3 => 0xa21e5748cb334ae33a2d5886573542aad20ac115bf321280b5c
        | 4 => 0x5426f21b98f7e4777fa7bd36ec37799a161dafaa48b2a35bde
        | 5 => 0x178fd6a90c18938daf66af976ed23eea0966026bcb6dc08be
        | 6 => 0x45cca9f714f8bccf72f6fe1b528a962ec1d1ca37d1a7c90
        | 7 => 0x9a944cda42cd3625ead6b87e02ca62292363f1e8ee59f
        | 8 => 0x11a8300999253d69a722a9238aa637f547ce1668cbb0
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0xbaabee046a8582de2fb809f20df8d814d85e4b9a11186467f8c99a0a
        | 1 => 0x200cc0cb13ba60d11515edcdb09c016112aca9037b0b9b158f10370c
        | 2 => 0xcd0050a46fe297d06ffe5924e0945c4e0312103e3be8fb6410a4f9
        | 3 => 0x2b48e64f83146f2cec78f8d94bf9d5d174292f991a924594a64d5
        | 4 => 0x6b881d618d4d85e51c68aaea0225d9250b7a1455c5e3224986d
        | 5 => 0xda51882f05c1a57665addc6e37a418519b2702b87f3c96c33
        | 6 => 0x17cbfaf0f77d22b1921d14a2f00414d8e3c6f60e7994fef1
        | 7 => 0x2506f9de976dd160b7f55b0082c3b400bdd5384ed3c11d
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x6623c48b1a73153b5702b87e16a26aae58dc9b8bf7dbbfa620b9f9383b
        | 1 => 0x1bdc39ea714d6cdac7acae56bde2269846299db68e9de5ab9ebec33cf
        | 2 => 0x4ea0b244565e837a12cba0d3096a0f56f92a61667a03433a01e4c79
        | 3 => 0xabe4f17deb956626df8d20a4368f9bb1ac4ed9e9f1c2def281fc7
        | 4 => 0x13fd2d6d3e6fc3824bf6fae510fc52ce08b25ee0c18f2b1cffdc
        | 5 => 0x21071450662195fdb760d7cf2399b984a6abb320eb0e8c0206
        | 6 => 0x31b5537ef8359ea857f762ace45752db24eb3d8f153616bd
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x2407ff0151aa6fbe8de5c65586a66e2702a8000b0966673cff76aec730b
        | 1 => 0x6322e13493559f1369aa61547c09b52c2de4b087f2636bee932adfdd2
        | 2 => 0xd445a4bd9e6cdf92648c2656ff80adb1cacef5a649162a066c9d77e
        | 3 => 0x184808d0bd436eef453e749dc0964680ffa7d80ea8406bd74ea647
        | 4 => 0x27c802b7ef625ec8710739aa6de78401eb297ba6e655620b4942
        | 5 => 0x3bc1d1952965bb3ffdab0bf0345d96508aa9c5ed878c5bcf03
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x69c28bfab314d93b6936a9c524a713f562e639ec4baccb25c13c7b71631
        | 1 => 0xe9ca090478111930d8cb0d8d7a734f548530578d3135b11d03e528aa7
        | 2 => 0x1b291da6766171f2e67513c7d2fe5f455e5733d68ca6ae0b0e7e8fde
        | 3 => 0x2cf8536caecb37c4cd25cd4ea8bf613da5c7a54365c7fb0fc85c55
        | 4 => 0x444a150e1fec0c3fcce1481334b8aa9dcd811098d54771b73d4e
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xee51b0d59c41affba3d0bed492d6aa397e58279c2be21008f3cc51f6663
        | 1 => 0x1cd34a0e019eb4f4e96cd377507e3d33e83747ce44a9c44fbef1e78766
        | 2 => 0x30e7cb778c13fb81a91aefa7f1eb38a4aa88da2c1a6662db4923e984
        | 3 => 0x4ba65b644f0a8232cd8d1f3760c284d9a71ce7d27b8c0527891537
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1d35d3de9ed241bd642ca4384284bf40f5d1e3edec309169a77f47b37c5e
        | 1 => 0x3389570a900eb1aaaeacee0504d3ca3006b27b5682c2d071f818e5879a
        | 2 => 0x51d4afabf37546072508dea57c947e687f141f7640c77a23970fdeeb
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x349648abae7c6ec8bed39eb085d31b4a9b9679f0b48a4ecc5006c98a71f4
        | 1 => 0x568e64a476981f96323fd46a569609a8be852b57902bcab78331c881c7
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5951c8f976ada6d9456993f2bfba3a73164c7149efeb13fdef10707856d0
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf8_16 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad8_16 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf8_16 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf8_16 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf8_16 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf8_16 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf8_16 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf8_16 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf8_16 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf8_16 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf8_16 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf8_16 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf8_16 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf8_16 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf8_16 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf8_16 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf8_16 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf8_16 8 15 16
def radBank8_16 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad8_16 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank8_16.get ((j * 9 + k) * 32 + m) else 0
def quota8_16 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,9505505,1185905448), (1,7923082633,22532203512), (2,73,114)]
 | 1 => [(0,9505505,1185905448), (1,7923082633,22532203512), (2,73,114)]
 | 2 => [(0,9505505,1185905448), (1,7923082633,22532203512), (2,73,114)]
 | 3 => [(0,9505505,1185905448), (1,7923082633,22532203512), (2,73,114)]
 | 4 => [(0,37367,241332), (1,203965,241332)]
 | 5 => [(0,37367,241332), (1,203965,241332)]
 | 6 => [(0,909,1274), (1,365,1274)]
 | 7 => [(0,909,1274), (1,365,1274)]
 | 8 => [(0,1,1)]
 | _ => [(0, 1, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_8_16 : PairBank := eval%
 buildGuardBank 8 8 stateBankCell gBankQ8 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_8_16 : PairBank := eval%
 buildStepBankFast 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_8_16
def bankAt8_16 : ℕ → PairBank
 | 0 => bank0_8_16 | 1 => bank1_8_16 | 2 => bank2_8_16 | 3 => bank3_8_16
 | 4 => bank4_8_16 | 5 => bank5_8_16 | 6 => bank6_8_16 | 7 => bank7_8_16
 | 8 => bank8_8_16 | 9 => bank9_8_16 | 10 => bank10_8_16 | _ => bank11_8_16
noncomputable section
def V8_16 : ChainDetailed.Page := pageOf 8 8 bankAt8_16
def O8_16 : Offers := offersOf 8 16 rad8_16 quota8_16 sharedEBank
def G8_16 : Mix.State → ℕ → ℚ := guardOf 8 gBankQ8
end
end Uniform2754.ChainDetailed.Product.Cell8_16

import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ19Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell19_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ19
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad19_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x51063e221fca41be9ed384b1cbfb75927
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1a6328e0021be0e2e18033a4b7eadceba63
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xb3090acdaba27850a9d2e41b9ad11d80059
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x24b695f182cdb080e2cc70aae1231c01b1f6
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x5964b96b63ddea2256f27735fd9af74bd2ba
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xba033272365b4cd10292e1bf3e694cb476fa
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x15f5cac8d06ca30e8b47e8b5f70d35a387a1e
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x26d626c84f43dc49ecb1a81a27de8598bbf19
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xfac1dfc16fca63cf4759f9545600ee286f2
         | 1 => 0xd0cc85fac467eaa83ea9c205a6b1fa548d
         | 2 => 0x338889c318ba0094c93cfb317a9e59974
         | 3 => 0x6652deb75a5ef717fa50e8ceb2bfbda
         | 4 => 0x8fe6c48ca31d0af0626077d56e829
         | 5 => 0x989bef788f288d6589d1bdad023
         | 6 => 0x85338ba848e877bc94a3e4627
         | 7 => 0x65f4c94fa9bbe780ae81d46
         | 8 => 0x47409af0242f2acc3593f
         | 9 => 0x2ea50b855b87569f4cc
         | 10 => 0x1d16c3ab4ddf56fb2
         | 11 => 0x117acce2c3beedf
         | 12 => 0xa33c7623314c
         | 13 => 0x5d13c203da
         | 14 => 0x3411f634
         | 15 => 0x1cac02
         | 16 => 0xf95
         | 17 => 0x9
         | 18 => 0x1
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x5df8b4da6eec85e8963961b4486c3f3cbb560
         | 1 => 0x118d36e151104e78a0d2523cdbc4cd4726a3
         | 2 => 0x1eb3e75f7f9042329443d32fd0dec43bca
         | 3 => 0x28a0fd85153876dfeaa9dec4735614f3
         | 4 => 0x2c89349d242a57dab09d5209ecf257
         | 5 => 0x2909dae6c32438a4c81f6082577a
         | 6 => 0x20fa1c1cf862d9cf39a1c733e9
         | 7 => 0x17f645f1aedebff416b1af96
         | 8 => 0x102cc486b8c5e08e9981d5
         | 9 => 0xa55d210b9ddcbc2d178
         | 10 => 0x6554d795f27852770
         | 11 => 0x3c195848c623ea5
         | 12 => 0x22ba94a2a086d
         | 13 => 0x13a615cc516
         | 14 => 0xaeca9908
         | 15 => 0x5fc51c
         | 16 => 0x33d4
         | 17 => 0x1c
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2304943cef6a506d45afc161a49192747daee3
         | 1 => 0x4469b7592fa5504c60abaafc8c566806d534
         | 2 => 0x5d9d0e61103d077c4bf93072a687afdd8f
         | 3 => 0x683d7a4d84a2c447164dc95c9a0820f5
         | 4 => 0x6422d5c5933b1e792d23d89812b391
         | 5 => 0x5474a8e023a841f8d49addb79a28
         | 6 => 0x40105a775454ac84f008566584
         | 7 => 0x2ccb7c1e8f925de9cf2f72ca
         | 8 => 0x1d71c299bcc3d161f69350
         | 9 => 0x1275995812604b21295a
         | 10 => 0xb2755636b14bec64c
         | 11 => 0x68b85611da8de6a
         | 12 => 0x3c03c58911bd7
         | 13 => 0x21bba41b45f
         | 14 => 0x12a7f78ab
         | 15 => 0xa2d795
         | 16 => 0x57ce
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x6cedd84d6c7b5932f5a6f0e33aa594af90b63e
         | 1 => 0xa93d34d003bda4c89527f661b878bff485e8
         | 2 => 0xc9540128d5260568febccdd77b4c461092
         | 3 => 0xca4f252a764f2d35c72ba4150ec11855
         | 4 => 0xb3334eca3282a075fdc91e001be8b4
         | 5 => 0x8e86cb0cadb05c516f68778eecfa
         | 6 => 0x67c86c748849317439a768a809
         | 7 => 0x4683e0d7db91e6253f5205f9
         | 8 => 0x2d67dfb996447c8c5b24d3
         | 9 => 0x1c09760dd1d2a9d8a44f
         | 10 => 0x10bf4fd0bc6b57834c
         | 11 => 0x9bd912576dd9b50
         | 12 => 0x58b114ef42ade
         | 13 => 0x31923cf0cfe
         | 14 => 0x1b4a12448
         | 15 => 0xed49b5
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x101e61897e20de6ac74e343e1596233072ab06f
         | 1 => 0x158a739db3811d83465e83a1429da91c0450f
         | 2 => 0x173b7851f5935049305d0a6c2d453a5e9e9
         | 3 => 0x15b114582193b52cd9b41b3e93d1db0f5
         | 4 => 0x121fe90e654bf25e512999b85150b50
         | 5 => 0xdcc4a50de6be4aabb04894613cf2
         | 6 => 0x9bba5e6d899752414cbc28dfcc
         | 7 => 0x6764ca0c15cd82c9d398d414
         | 8 => 0x4173629938ff45e9c5cf1b
         | 9 => 0x27e5c899e3fc4111e34d
         | 10 => 0x1798d0f8c10d2ea5dd
         | 11 => 0xd9e28e6e931e352
         | 12 => 0x7b39a8137f88f
         | 13 => 0x44860a71ad0
         | 14 => 0x25909020d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x20f74617fe31c01990b00854ba41c4bbc4971b4
         | 1 => 0x2770477d355eb28e56518e2f3f0a2fda893b3
         | 2 => 0x2770a3c0e1b582d66e8fec50c8e68912c53
         | 3 => 0x22c4884dc5218f60d0ec8dfa6e312e290
         | 4 => 0x1bc158edd5b265d1b903f98572f77dd
         | 5 => 0x1467dc5ca96f82b03c5924a5920b7
         | 6 => 0xe06582158a902e5f4065547aab
         | 7 => 0x9220b9874fad646c601dd76f
         | 8 => 0x5b28ffc4e0befc53eb6302
         | 9 => 0x36f2f9e388af5ef90d48
         | 10 => 0x2036f4ea2650ef14b1
         | 11 => 0x12762050619f334c
         | 12 => 0xa61c16b52b39e
         | 13 => 0x5bf0f0ef835
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3d8b4c7a5cf281281fabc5007d8ef894ceb224d
         | 1 => 0x43820db8d5b36a39bb7ead8d66d64fd5420a4
         | 2 => 0x3f7e38e284928bbc4c846e72032ff358885
         | 3 => 0x35642d97201c957e1b6306ae032c55b63
         | 4 => 0x290f13aa2ea11ddcc3aa5fc640b3377
         | 5 => 0x1d53ae822ed620b1c6f9964c398dd
         | 6 => 0x13b8146fa08764823c050c0e28f
         | 7 => 0xca10b417af5d6905f6753082
         | 8 => 0x7c74767390f1eb3e2aaec5
         | 9 => 0x4a4641733cb2a55c836e
         | 10 => 0x2b33a32579eabe1738
         | 11 => 0x1899c81fc85120ca
         | 12 => 0xdc32eadb6462c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x6bec65c59d59d8ba8a83a298a4ed56fc049318f
         | 1 => 0x6e4999bd8014c594d40836249574b7aef8b67
         | 2 => 0x6287a083fec72b74a4b11d4e4c166515712
         | 3 => 0x4f9cff9f607221eea65a13ecd0066665a
         | 4 => 0x3b522f240f823d6d2eb40a92e8cff13
         | 5 => 0x295776303b443840ab93c5f0b88ff
         | 6 => 0x1b46dea4410b8423b779e3deb4b
         | 7 => 0x11377e5e3a4f91b720f60ec48
         | 8 => 0xa7c07b3ab395cc572798c3
         | 9 => 0x6338c7109cdb7bf13196
         | 10 => 0x394cbad795603d84a6
         | 11 => 0x20705041376d375d
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xcd566cdf351f9c6486a1656fd6ebef46d
         | 3 => 0x17394b3e96373c05fc2058186b2ae5ae4
         | 4 => 0xd854fac47105bc7c8566bec5bb3f95b
         | 5 => 0x43416e2b3ad2895b3588c78565b65a
         | 6 => 0xdae625aa98b09234e5f97beb167f
         | 7 => 0x20c1975e8579d1481303443deb2
         | 8 => 0x3f88441bdde56714888327259
         | 9 => 0x6a65d43c3659d47e5eb6c8e
         | 10 => 0xa0562888b40a9a947a2da
         | 11 => 0xdf72a57d2eeead9d143
         | 12 => 0x1256c5a2cbb8eaf9f3
         | 13 => 0x16fe4fb5d944b86d
         | 14 => 0x1bca63e8d9be0a
         | 15 => 0x209bef5857b4
         | 16 => 0x2558e4e3db
         | 17 => 0x29ec41c8
         | 18 => 0x2e45b2
         | 19 => 0x325a
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x12c4598c5ed748a369c85379f67e52cc733269
         | 1 => 0x4475414cf5f1486fbc29c5ee9e474e5ec1862
         | 2 => 0x1fcab776df656eac823ea94b61e48760f2c4
         | 3 => 0x786f7343b88064856aecd0b2a9dc6a8d93
         | 4 => 0x1473424b705669ffac27052357bc2576d
         | 5 => 0x2c9f25a8ed6355a7600dece4d37f6a4
         | 6 => 0x52976dd9e15d795cfb335ad7c14cc
         | 7 => 0x86ff22d4218ed874686e909cd56
         | 8 => 0xc8d017c65e78249975c7a5fc2
         | 9 => 0x115ed90c5941aa9937bfb39d
         | 10 => 0x16bb323e95ab86308aaa16
         | 11 => 0x1c75f5eced6edcde123a
         | 12 => 0x226571fa8c5b27edfe
         | 13 => 0x28649ab8b3f83406
         | 14 => 0x2e53f65fdcc021
         | 15 => 0x3419b6ae4baf
         | 16 => 0x39a15ec591
         | 17 => 0x3edb323e
         | 18 => 0x43bb93
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xdbb7327b0dca58bcb2e5446edf77bb6c8459762
         | 1 => 0x44eaca218a5946d9be22080960e5d6a17dcfc1
         | 2 => 0xd9869855b0541b503d8582e5f5d943aa86b9
         | 3 => 0x208cb4a1873268760833006b413785ea18e
         | 4 => 0x4105c4263e9a63e4f840c54bd63985e65
         | 5 => 0x71c35dcf09320b7edade3f2c161e316
         | 6 => 0xb3a19ee269090bea067022de9fe02
         | 7 => 0x105a46a2a27580319954091504ee
         | 8 => 0x1657ca71aa3acf7e6fdc64979f
         | 9 => 0x1d023a6971f3f7df6f87d11e
         | 10 => 0x2425a1004e138dfcbb7593
         | 11 => 0x2b8fd691bde7aa716b99
         | 12 => 0x33139147b5289fde94
         | 13 => 0x3a89ccac4abec465
         | 14 => 0x41d220a540c2cc
         | 15 => 0x48d27af71561
         | 16 => 0x4f7688fd57
         | 17 => 0x55af01de
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x5724e4ee4c2aed6c986ad7a979f80d1e66927ace
         | 1 => 0x10c2d40249715713f3e6aaad840896fa2656323
         | 2 => 0x275eb6868445720b001ba55477703b6e5d397
         | 3 => 0x4d9becca4d0fffdc31e5f6fd1ede78d5881
         | 4 => 0x86e83272cdde447cc02bb413fd00663c0
         | 5 => 0xd4d2df16b68b14e8619eaf69eb1445e
         | 6 => 0x136ccb13a1513ed2f7a56d543c510a
         | 7 => 0x1aa8cda01637babed109b9d4bddf
         | 8 => 0x22cb70bfabea16dc4f21b322f6
         | 9 => 0x2b977c3d295cdb8a8567625e
         | 10 => 0x34cf83db8e13f072e28ca1
         | 11 => 0x3e3a757b7b4d108a9956
         | 12 => 0x47a5ff9bdd3263888e
         | 13 => 0x50e77b863a68c6b7
         | 14 => 0x59dbec57ce3bae
         | 15 => 0x62677bc6f4fd
         | 16 => 0x6a74b966e5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x11504fe457561c0f6290e02fcc8d540e6901bb0b0
         | 1 => 0x2a14db80f71426f4f5ba75f2caf5fc558b71902
         | 2 => 0x54a1b04f1605c0a2e11d87fa987b0bcb69b77
         | 3 => 0x955288c85754571fd05a156b1c3ed8bfe35
         | 4 => 0xeeccdbc36211ca587e29905abd0cc044e
         | 5 => 0x16153089cb617b46eca5d23836aa60f1
         | 6 => 0x1eaebb3359bba373fe7281b3d2e53d
         | 7 => 0x28804951f6904cf9387b7473b6f8
         | 8 => 0x3342e6317edd02b4feef77a6e6
         | 9 => 0x3eab974af9f9891a681abc3d
         | 10 => 0x4a7222487c0a2d17a4274e
         | 11 => 0x56550d6786c55cea3ecf
         | 12 => 0x621b8afe2df0984aa5
         | 13 => 0x6d96035920363c04
         | 14 => 0x789dcabc9a231f
         | 15 => 0x8314668ba89b
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x297151460773866e92b361ae6b1f00be22dfa1823
         | 1 => 0x57178fb384cfd5834ae9a652fb77045b2e98abb
         | 2 => 0x9e42bceb520eb52a268aa27a05052fa57838a
         | 3 => 0x102e9d154b2c06a3c7f1b9b151b75821dc75
         | 4 => 0x18693cd0f29313b6cf35a340094e3c25e3
         | 5 => 0x228039f66343fe039392b4841e0fcede
         | 6 => 0x2e3b52f5645529ff8063e588f9ac15
         | 7 => 0x3b4afd5f2b0579de19e0f8c0a58c
         | 8 => 0x4955316d26c0402daf4500f8b3
         | 9 => 0x57ff3e28e3513ddb9af9ab52
         | 10 => 0x66f434d16afbc296b2ffeb
         | 11 => 0x75e878c72c30e00e5072
         | 12 => 0x849b430668114df83f
         | 13 => 0x92d6d4370bbc7212
         | 14 => 0xa06fe26f1ba423
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x5553762f3c8005381742e73538ab0c9ee05c7e478
         | 1 => 0xa1e9c0dc547fe816a4c93ffbae351be741644e5
         | 2 => 0x11138b184b3b3c9567d8cbd0cba74e78969d8f
         | 3 => 0x1a66326e52215d59c5ac1e1367852e671ba0
         | 4 => 0x26172812b0d95c536894dd7c80d2036b1b
         | 5 => 0x33f63e27c48bdd430f7db302ad09da39
         | 6 => 0x43af07d32be5bf36b5cf8415ee17fb
         | 7 => 0x54d87c62d4872e9ea71c050eafa7
         | 8 => 0x6702a506cbdb9849e18f7092c6
         | 9 => 0x79c07d729753a01c4a6f6b82
         | 10 => 0x8cae13d8d06120924a2b6d
         | 11 => 0x9f73b45af02f183dad42
         | 12 => 0xb1c7090e9fb9c3cd56
         | 13 => 0xc36af23d2edd5742
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xa0054dfeeee8e62b3052e51da0542119cab284c10
         | 1 => 0x11917657e7c56a85b087e2c3b9b92fbf3e2293eb
         | 2 => 0x1bfc524550b9f05e8542afcea0050277da6cc0
         | 3 => 0x295df35b15eac1a212eb749c88de4407a966
         | 4 => 0x399824e72a262aeae6822bf5bbd601c9cf
         | 5 => 0x4c58af8aac5cbf3ebfa9ae52cc534df7
         | 6 => 0x612a30970a34a33ac38b1e829eda78
         | 7 => 0x7785eea98b3c3593eea84840ae9d
         | 8 => 0x8ee24fe72fe9ae2db6821a720d
         | 9 => 0xa6bcc5eb5722971621cff456
         | 10 => 0xbe9fa6111e83fcab62e79d
         | 11 => 0xd624f07d0be5da95d130
         | 12 => 0xecf7077c3fb6f457ac
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1198b57989366d079ea9d415aeb576cbbf61887c5d
         | 1 => 0x1d133e286bc775cdcf3e78370935b6f0d7b539e4
         | 2 => 0x2c344a3758a171414ba5d6d086873ba9579455
         | 3 => 0x3efa7b827dfff7f96aa71f7617a9d451581f
         | 4 => 0x55208794016a8c569a1ac6e9fdc50e1049
         | 5 => 0x6e2b161ab8ac39c37977633c5f36937b
         | 6 => 0x897db31bc896581d515e9b2dc3e672
         | 7 => 0xa66ea8fa6ca9ac6c7f877f9bbae5
         | 8 => 0xc4562cfb64f9450b43ed12b1c8
         | 9 => 0xe2984fe8715cc1e3133510f5
         | 10 => 0x100aa88ab8ddcfc738c25ff
         | 11 => 0x11e160d69384d215fbcaa
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x221fb7abbec63b0d86183343933903a60f10
         | 3 => 0x3dcf1b77ad799ecb8331c5926acdd6023c8
         | 4 => 0x2400b2d5e68bdfccf843b77536951e9512
         | 5 => 0xb3265a977ba5cce8f5813f224e16a68b
         | 6 => 0x2474555c5a4aaee69b45f586f77105f
         | 7 => 0x574e3efc214324c01456cf27cb539
         | 8 => 0xa95fc18aeeea2a7d9cdba65b7ee
         | 9 => 0x11bb56f35a05ee6656a416efe0
         | 10 => 0x1ab9c22b163d46fa99872bdc
         | 11 => 0x2540386589665d6671860f
         | 12 => 0x30ec3eadb41c9aee3bce
         | 13 => 0x3d58bd37384c8bea6d
         | 14 => 0x4a273ddd86427b20
         | 15 => 0x5704ca1a9cda20
         | 16 => 0x63abce17ca28
         | 17 => 0x6fe4271b67
         | 18 => 0x7b822f51
         | 19 => 0x866551
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x31eca926ea839af56271a0fe7eb2bb9098b3f96f
         | 1 => 0xb62684219feb2024e9194c44956040cc0cf3016
         | 2 => 0x54a551fb17fd45ad46e51be529d6cae87aa97e
         | 3 => 0x140c8aef175306db453d2bc6eb6645c1915b7
         | 4 => 0x367c6e9143bcffcd3f3e4ed19ee9d466694
         | 5 => 0x76eaa7e06e52a334e23b401b48a86fefd
         | 6 => 0xdc27c2fe400dfcd3cf71a6e63565708
         | 7 => 0x167eabe7d054ed0c4fa36bb0c3de30
         | 8 => 0x2177be84672ade767e062972477e
         | 9 => 0x2e53b5be9f1de6d81e05fd96b2
         | 10 => 0x3ca1e02b3364aedbf06bbf23
         | 11 => 0x4beca3a4b3c3688c729bdb
         | 12 => 0x5bc4bc27f51e4dd022e6
         | 13 => 0x6bc744793b7190ce24
         | 14 => 0x7ba02dfbc705f1ab
         | 15 => 0x8b0a87d8182f41
         | 16 => 0x99cf90867279
         | 17 => 0xa7c534846d
         | 18 => 0xb4cc5c29
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x248a5ef36b0fab40775e5d8fb25cdde55bf1744390
         | 1 => 0xb77da341436cda722693190cb5093f79324dd443
         | 2 => 0x2436159153580a2a95ea6ddeb126e9cd52e5229
         | 3 => 0x56b8c6315a9535cc0e5217f74ab07920d3c72
         | 4 => 0xad4824723e6574a9d0e4ae71cc236f3370a
         | 5 => 0x12f3ce6f043dfe4b7dd0d8514151478aae
         | 6 => 0x1dee6c70637eda84b96e92f1424300d2
         | 7 => 0x2b9a99b0e57a0f537fe9a47b486498
         | 8 => 0x3b95fd87917b49a73e0992f63577
         | 9 => 0x4d5f8c98ff98ceaaf9db62ce90
         | 10 => 0x606cb3c98ac5e4ae1de3c8cc
         | 11 => 0x74379f525dda831d5e7d8a
         | 12 => 0x88476b041285a2d5ee4e
         | 13 => 0x9c33e5ff72d55af578
         | 14 => 0xafa67e5124299370
         | 15 => 0xc2598782aa2653
         | 16 => 0xd416ab7d66f6
         | 17 => 0xe4b506b324
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xe7fe1662ac4afa1e85783faeb1f396f1b252102053
         | 1 => 0x2ca3a6a383afa3c9a0b2fde17dda2a1befc040f00
         | 2 => 0x68e2aca8f2a9c0c7e2596aa4074c7aa574614a2
         | 3 => 0xcecf84223dd3dd9518441982dcfe66eba44c5
         | 4 => 0x167931a1555119e98cc7554c4caf9fc49ee4
         | 5 => 0x2375bb9bd1465d8903989879921aa0603d
         | 6 => 0x33cb08dec1b017442614d44430806b1b
         | 7 => 0x4717deffe62fade1095bc9061ab134
         | 8 => 0x5cccfbfe57fd8f93f0d787f86733
         | 9 => 0x744723942dd45ad67ccb5863c3
         | 10 => 0x8ce278713a96b17c7f9a0ac5
         | 11 => 0xa606a8c54d91cac6d6d2ca
         | 12 => 0xbf2d5b21e9793aae06af
         | 13 => 0xd7e4a3df891b4e56fd
         | 14 => 0xefcf0621f0333e04
         | 15 => 0x106a2185421fa67
         | 16 => 0x11c2483b80cc2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2e1af0e9c5d09d858c92392bc36e3f399b61ad6f04d
         | 1 => 0x7018f2593660d064c4ff2d57a558ed22d21325e49
         | 2 => 0xe180ebfc4f51dff394193b42cf8006c82815c29
         | 3 => 0x18df6e39e0cef64a6e5b9c9b27f47b86c514d0
         | 4 => 0x27c8f78916155667bdacc5445567970ba41a
         | 5 => 0x3ae020d5570fff63c539288c36821b7da7
         | 6 => 0x51d10593d8cbe32de43f90e58be4d9dc
         | 7 => 0x6c037aece15d32ee6ebd7817ee2025
         | 8 => 0x88ba5d75f271cf8458ec3bc864cc
         | 9 => 0xa72db17ccdb96650ba725a8fbb
         | 10 => 0xc69cba90c1e4fd75e2b0ab7f
         | 11 => 0xe658aef5e08bec3ceac603
         | 12 => 0x105c9dd016d78ab092080
         | 13 => 0x124711fd95f9a777cea
         | 14 => 0x141e71dc1f3764233
         | 15 => 0x15dda584305f36f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6e61c70abdd030277f84ba23ad80a2c84fcf830d5dd
         | 1 => 0xe808e9fc34b3dcf27eac90b60ae80966aafc42bbe
         | 2 => 0x1a5bf24bdcffe9e2abd785c1e1fca0e5649f6d1d
         | 3 => 0x2b21df84e750f82532275b25e62df8f84449c8
         | 4 => 0x4113fb06d83eeba15ec28fe49038c2149f36
         | 5 => 0x5bfddea1f99cd8e6faec9a9896eb5928a5
         | 6 => 0x7b49da5a8c13c789cc6879144663fa78
         | 7 => 0x9e23fe6c6de293e815efb84306191a
         | 8 => 0xc39c3ad8d2458eebcb3a1b20551f
         | 9 => 0xeac09c50fa2a3cb91fb6a4023f
         | 10 => 0x112ae73cf440eed971853383b
         | 11 => 0x13a9bdf199b10c9ba868265
         | 12 => 0x161dbd92de12a8b633022
         | 13 => 0x187dec51b410ccec7c3
         | 14 => 0x1ac30ebc34a6bf306
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xe34d874ae153ea964a3ebc7b2d6e45dea4fbb88f1e6
         | 1 => 0x1af6f67058d728997cb4b0dfb90e927ed1c7ad1fa6
         | 2 => 0x2d82fe97195588434c4af14ea7de5c0eb0b58dca
         | 3 => 0x465f529131dab9b6e9b1471158ffa2c569dd99
         | 4 => 0x658e12cfb8a25c66fccc25d1583fe9fd1466
         | 5 => 0x8a8f3e31b0fbaf311f9eac1ab92fa8a2e3
         | 6 => 0xb48200fc3d044ebd72c355456ed80852
         | 7 => 0xe24e61d8000ebc1aa30faab5434812
         | 8 => 0x112c9c06ce0532b60647551c74779
         | 9 => 0x144d13647ab5bac46beae982c6f
         | 10 => 0x17759f71068d5b2f4ef6fd894
         | 11 => 0x1a979ce1d246140fd6023f1
         | 12 => 0x1da6a263b6b2d7e99f369
         | 13 => 0x20987a558a43235f467
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1aa585f487956850db23597b17ecf6a9c386e10ae708
         | 1 => 0x2ed16681b998e03bf153ec5b9c3336f4211eecded7
         | 2 => 0x4a983845d6d8f3da19a99398f243cfc5b0cfc998
         | 3 => 0x6e4821a780985e0fdffa9c5dd731cad927457e
         | 4 => 0x9991394dfdf49a8573b28027acaec27753ee
         | 5 => 0xcb98bc3d91aaa0ea0b40c0a3fb6c05d5c3
         | 6 => 0x10325e6ddc1bd3cac3972ae32006caf3c
         | 7 => 0x13ed17fd52111a82f3d625c474e9dc0
         | 8 => 0x17d2c713a5f8b1e5752f423e3dd60
         | 9 => 0x1bcda4a5de77205583e855a6212
         | 10 => 0x1fca0e299da017a12071f649b
         | 11 => 0x23b6fcc45dd0f4749f7d97f
         | 12 => 0x278624618be1de5a97061
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2ee373333893f28bb53473f86630ac5034d38522b7f3
         | 1 => 0x4d7dca629d9ccf355c5b0bf9a6bb89af0dc74e7e7b
         | 2 => 0x75d5e9154114d79bbc20590d35fadca263da14d0
         | 3 => 0xa7e8fef5c47e68446374cc14996927efe2cd90
         | 4 => 0xe2fef6943491309b1f3a9ee82b25ed5b9d59
         | 5 => 0x125cf5b9c4c9a9ccb864d45615a6369fd50
         | 6 => 0x16eb92a9205add25cbb4ef92cdb087577
         | 7 => 0x1bbf7c47ee554ac154ee3abbe81d49e
         | 8 => 0x20bcb72485029b0ed6521500a7982
         | 9 => 0x25c93f5e838ca0814ad8e340abd
         | 10 => 0x2acdf6000a5256dd064c20ffe
         | 11 => 0x2fb705edc4392c0425712d6
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5b4076a4cf78448fa9702acf343259a7f5372a
         | 3 => 0xa54bba3632e85da27d885fbe8c5a080a1f133
         | 4 => 0x60490df69bd6b074507aa9c8b7766b060215
         | 5 => 0x1df20efe3071b2e2ff6364a51d8ef5fcfa9
         | 6 => 0x617f82a1f446ebada3d129e7461bb03c9
         | 7 => 0xe9816b4dd0d2a36172ffd51a565f1b9
         | 8 => 0x1c50306af2c34c2e4b88ff2a51758a
         | 9 => 0x2f6d36812a7f4ba5cc37303020e5
         | 10 => 0x477ba861904cf32747b225390b
         | 11 => 0x63a2d6811a9ca92365c1e3a8
         | 12 => 0x82db5ac8e75dc526f1c4fe
         | 13 => 0xa416cf33e787d3630028
         | 14 => 0xc658885c0cfcec645c
         | 15 => 0xe8c29ade3d772c33
         | 16 => 0x10a9ae80e9285dc
         | 17 => 0x12b4b4509a1f0
         | 18 => 0x14a5eedcf8b
         | 19 => 0x1677eb33f
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x8582473ade427d9bcc00af91710f8c2c1fdf3cdf20
         | 1 => 0x1e71dd0a60d96421311355604a0d1d801947176498
         | 2 => 0xe25fcf1615ebe93f5b31eaa7e8f41cff14fed189
         | 3 => 0x359eb3eaee0aab861ea5ff5d2c666f3387fa5ae
         | 4 => 0x91b91cbd83c18c2fd0d9cf547fdb9aefed64e
         | 5 => 0x13e0c762253d3ae6acae7f005ee392ca7e9a
         | 6 => 0x24cd39e5aa7f1aac5b1eac1b921f444d4c
         | 7 => 0x3c2a5a47c54637a21a9f3fc81d6ad238
         | 8 => 0x5983e84247a902d601e42793d821cf
         | 9 => 0x7be9376a2eb355f5b4d97fe2a342
         | 10 => 0xa22cdfd4545e8a23753158131c
         | 11 => 0xcb14546a24127d58ce9f5c76
         | 12 => 0xf575f7fb6e23df2be0b4a8
         | 13 => 0x1204941ac768e86c6cb3a
         | 14 => 0x14aad57c1358dfb137f
         | 15 => 0x173e9ce8711f21ee4
         | 16 => 0x19b6c2af47999f7
         | 17 => 0x1c0c3dc68142f
         | 18 => 0x1e39db38be9
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x61b8107c554a03c9b09a41023f79ece38988dac4d21c
         | 1 => 0x1eab8e8da58f993091ef30a1c76d0634c7c4eb3ed6c
         | 2 => 0x60d84e95846c5b78f2d510e3bdb12829a808cd70a
         | 3 => 0xe7eff7fa58a83fd0f9ebfa479c3d164f9d8d542
         | 4 => 0x1cf73591fb969917df57261eaed0818e778636
         | 5 => 0x32b0990945a703f6ca9c80655189e3845c88
         | 6 => 0x500e248e2db351234d76b79f794bdaa54a
         | 7 => 0x74a0347b22e83eaceab5085b9eeff741
         | 8 => 0x9f5fc728278ae10c5cd27d4e5248b9
         | 9 => 0xcef3ba3665cd3c9bcfb8b25b1376
         | 10 => 0x101e9690dcb6dd46993c3724a3e
         | 11 => 0x136dade22017e19d61b9940de
         | 12 => 0x16c84baef9a0afa66bd92bb
         | 13 => 0x1a1d04aa3712969560cc5
         | 14 => 0x1d5d5f90f451d322624
         | 15 => 0x207db633f106e3110
         | 16 => 0x2374f2c5910f84a
         | 17 => 0x263c3efbac8f4
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x26c6dd4318c812711506ddaa7429a348b0a7327140fa0
         | 1 => 0x776269058a34546b551a73fcc15f4fe1f8b17cde6f0
         | 2 => 0x11883be4af4fad349c73145b97174f4c93ba59e0aa
         | 3 => 0x2291f4d83e8a38d8d1eba3afd2537bb22799d0c4
         | 4 => 0x3c1b5e3f7b9beebc52193bfc49a1a1326f42ab
         | 5 => 0x5ed7751e8958c6b13483e28fda97ed4be796
         | 6 => 0x8a874ca9a778d93a7cd3f95896e43231d5
         | 7 => 0xbe26e4a12810a021d806437e949365f4
         | 8 => 0xf8371998995dba560177e800700e55
         | 9 => 0x13703534c204bfebb9f41fbff7d4b
         | 10 => 0x178d545f37cb366c632f0256307
         | 11 => 0x1bc158355c2e1c1163815631a
         | 12 => 0x1ff5cab94674843f9579408
         | 13 => 0x2417a01a2b54e1f693506
         | 14 => 0x281736ec4feae817941
         | 15 => 0x2be81e19ddf10736e
         | 16 => 0x2f80bf3ee05ef4e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x7b4dd02a902d2c8cf2c24a195375b4f15df24a7ad8fc8
         | 1 => 0x12bccff0e2636aee3c640365310ead73ec581de11272
         | 2 => 0x25b1d03ad66818f163f2c0a86b0f9e48e81354617c
         | 3 => 0x428616f40377fabdd51b4424bc281881c2f9895f
         | 4 => 0x6a68bb190d5375bc5b3af04b7ac2ec8bd3a8fb
         | 5 => 0x9d787a3c99e7cfae26b808228f0294720019
         | 6 => 0xdad5042817adc1ee9a6e8969b861ab3148
         | 7 => 0x120e765a4fddf04bf4765c1bead494e7f
         | 8 => 0x16db5c1bdcb6a3a09aeccc0cfab0174
         | 9 => 0x1bf2933794a4c9f77a0888515baa2
         | 10 => 0x2133e332528b08e8a57f7337746
         | 11 => 0x26821370801df3c5f74fd794c
         | 12 => 0x2bc3c784486a9c6bb33368a
         | 13 => 0x30e3bd8ea6ea23eae6540
         | 14 => 0x35d0adeaea352f8cc55
         | 15 => 0x3a7cf8537c8e5390b
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x12735c9177cd6d9958496248957a2e7cc4f8f2ebc41800
         | 1 => 0x26c938ee68b0db1f258588d3c118e94c985d81935e44
         | 2 => 0x467fad970722e065fac6a9ba6c177b1d4c798e43cf
         | 3 => 0x735c6d5b0ad3bd2f4800362015d5025ec07d012e
         | 4 => 0xae0f252401f2e9d823842caa0877a7e7a82d68
         | 5 => 0xf60bc6d24b1f02d534c3c02537a22dcc5ae8
         | 6 => 0x149c20791c770c22870fb71bcfc76eef529
         | 7 => 0x1a6fb155fc9547dbcc7199da5f718d138
         | 8 => 0x20b34dbbfb6162656725df33f2809f8
         | 9 => 0x273e8329af4db1c1d9e58cd2e5465
         | 10 => 0x2deb6c227eeb8007e0005ea0f87
         | 11 => 0x349848441d6c07abea488dd3e
         | 12 => 0x3b282a4b3397b8c9efc69d0
         | 13 => 0x41830f5bd3f401033a194
         | 14 => 0x47959e7d7379a3b1d65
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x25fea644e6e7ebfcdb5750356619a9054704d87e4616ac
         | 1 => 0x481e22a5706e543487b31daee046074e1d056e00928d
         | 2 => 0x79b95c0e786de987120bdb57bd2acaa2066e24dae9
         | 3 => 0xbc37de4cd76b73aa41950d7bbfda7aa3bccc7b97
         | 4 => 0x10f9f785ac89b27ff4a34eba69470f2bb6ca793
         | 5 => 0x17299e5e4099a078d4fb7ab464cdfacadb54e
         | 6 => 0x1e2cde1f84e81f7426816fe812ef1a69589
         | 7 => 0x25d4e9d9c6784367aaa911629194b1e2d
         | 8 => 0x2defd5cf2df9ffc402d5c45ad203b4a
         | 9 => 0x364d006e9526c06d97f88b409dd79
         | 10 => 0x3ebfcf433d36275f6139a04dce5
         | 11 => 0x47211a6e85632cdbc576a0bf8
         | 12 => 0x4f4fae71c1659d367ae5fef
         | 13 => 0x57303b7bd8b0b892248fc
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x47442d28d6ca2116c6c6f299b7b3a904c2a4d847e170f1
         | 1 => 0x7d3783d26b8d5a12a9519937594df90cf10cd49824c4
         | 2 => 0xc7827fb634dd5a75b2b38e98db941fe43125822e4c
         | 3 => 0x126f64da321b125a52816964d810624e24277f749
         | 4 => 0x19abd5410996bc176d54e16864c76a50611d16c
         | 5 => 0x2208e90aa2d40b252ee36cd5987de43d98ed3
         | 6 => 0x2b52588c6132527e31fae64ccf3a0769a72
         | 7 => 0x354c171e2081ad3506781d58fb3ecdbbf
         | 8 => 0x3fb8c70202da4b24552795342304e0a
         | 9 => 0x4a5e27e817f5f1ca0c59413ebd709
         | 10 => 0x5507b43b019f7e5dbae0055ea4b
         | 11 => 0x5f87e00bb7b9ae3989c87d47f
         | 12 => 0x69b86c53988822ec41f05e2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7d678ae0f06c7a45bcb20b7b3ba44235fb4b18d15f1460
         | 1 => 0xcf4184fa0e67d917d4fd92a77f0140e3a2a0b185b3d7
         | 2 => 0x13b29e8bb137a4738a8c92fe16f0c358a6ed270f9b1
         | 3 => 0x1c1195d1ccf346c7c3db22bf3fb5d127f67dcc0e9
         | 4 => 0x25f23abb41e74ed5b3f153ac239beddc73cee31
         | 5 => 0x311da6d7e4e784545b09c37bd5a1be1312c73
         | 6 => 0x3d4e24f3b5da3234d9f6bfd984315443634
         | 7 => 0x4a380b2db1930c9603da179d7ef07da98
         | 8 => 0x579080dcb2976cc6b196a823f36b052
         | 9 => 0x6511efb1651c197e20eabd275b3af
         | 10 => 0x727e7eba9de22325825ab15dd3d
         | 11 => 0x7fa12087a1330fed56a557e6f
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xf41b7000d5433b27b90221f27a29d7518208e5d3
         | 3 => 0x1ba3105c4b9ba991cba3f48143afbfb835c36e5f
         | 4 => 0x1019538daf6c80bc06c23e20ceddd015d4499bb
         | 5 => 0x501ca1eb34e98ca0f806a2824bfa1d67eaaf9
         | 6 => 0x104d60ffd438249618d07442af99296eafd6
         | 7 => 0x270b4661816fa50468b66e772f3ad289b3
         | 8 => 0x4bbf7b48e4c9a51c2fa32603effb09f7
         | 9 => 0x7ee2383fbd3fe7b0de3d7bb6dcf6b1
         | 10 => 0xbf3e68d7e88f057125d521c6d641
         | 11 => 0x10a903c3c4ff070529cd34109d9
         | 12 => 0x15e16e574b70b4cb3c4ab0978
         | 13 => 0x1b6fedf6a98bdc571d07676
         | 14 => 0x212a4184aaba3e4fd901a
         | 15 => 0x26eb4c8df48ea2f0783
         | 16 => 0x2c93ef7416c7c29a0
         | 17 => 0x320b0def0b902e5
         | 18 => 0x373d21d52d1ba
         | 19 => 0x3c1b9783ad7
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x165265364c9195a8b06c8ef9997527a442928191e0175
         | 1 => 0x5171a5c8fa79092ef1753d90b085edb1c642212faa7c
         | 2 => 0x25d98170e6cff1ce637108e25b518af6e23c69de6cb
         | 3 => 0x8f723eb1842e14e865c41f73a2734f3a04f8f343f
         | 4 => 0x185d9bc53318d9a2fd63e8ff4a5f66800b093c82
         | 5 => 0x352e176900ad1d25738dd565ef55ea74bfd16e
         | 6 => 0x6274fea68e111508435c16ce1ab3deeedf6a
         | 7 => 0xa0f6d07ef922ed7f8af2b7ef4edf9317b4
         | 8 => 0xef7c7cd88ec45b3fa65220ada836ab4b
         | 9 => 0x14b820672877f2ca566cdbe3c75ea83
         | 10 => 0x1b1e0ee000cfe23b24290845ef26f
         | 11 => 0x21f4f8841fb28f547a15623214b
         | 12 => 0x290b17d721ba8ff1739377767
         | 13 => 0x30342fb793edb5b3a8799e5
         | 14 => 0x374aa627418155a992a5c
         | 15 => 0x3e2fa438625449f6362
         | 16 => 0x44caab71ebd2af5e8
         | 17 => 0x4b08e97dbbf01dd
         | 18 => 0x50dc75f36b0c8
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x105697cec959c138f8a898c7926518b6885c619392017b8
         | 1 => 0x520c68e533ec2c2dcc5b0221f4db80320305cb39854c3
         | 2 => 0x103155bcccda7b0f0fad52386d0998ca6f2d81209912
         | 3 => 0x26c7f6b1edfb99a008f8119db1b917f4de6a0a8df7
         | 4 => 0x4d7e02d53465ec69ce61ac6c8262328de279b0f8
         | 5 => 0x879cc8f641558e50d6575e2c17cb3003e8e9c9
         | 6 => 0xd62d1beb3743941c9483884fc7a16841d507
         | 7 => 0x1380442f871550ee7f01ca275c4d366d941
         | 8 => 0x1aa627f4538cfd32a53fbdd887328e493
         | 9 => 0x229ac4f6148e6956b54a8d3f586b1f8
         | 10 => 0x2b201f026da2011faa97e49897859
         | 11 => 0x33fa58ffb67fef0f7d696e2fedc
         | 12 => 0x3cf35edbfd1596b27e6009062
         | 13 => 0x45dc94d69f7b660d6906b79
         | 14 => 0x4e8f41086b63a693d31bb
         | 15 => 0x56ec38873e4120cc610
         | 16 => 0x5edb2ce9c75593869
         | 17 => 0x6649d3dd236bea3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x67bc268f84f9be1d20d39e27e4caf7ef437dac9c91716fb
         | 1 => 0x13f616c418d368e5c1eec8325933c9105da6fbe609feb3
         | 2 => 0x2ee73dc2937548e8abdf1c2ef67be1b1d81dafcf3c21
         | 3 => 0x5c7c55316b248daba1bf09679829267d399cdb1bd3
         | 4 => 0xa0ce4d3f915ec5c06f950ab7f83e4cc81c4ff046
         | 5 => 0xfdbc09697b813034dd5e71dd190d5fd0cc3a8e
         | 6 => 0x1729d28596496551a1d460c922249a2c03bf4
         | 7 => 0x1fcb9f5faa768f352021100881f8a49546a
         | 8 => 0x298113fe9d888ef10ab358d45635f8338
         | 9 => 0x34012c900a7dd303b4f890f1cedbed7
         | 10 => 0x3f029c73aa6b1d44fa68eabcee7da
         | 11 => 0x4a414099d912b097b08aa36b2af
         | 12 => 0x5580ff8fe4f9151def1d26c00
         | 13 => 0x608ee33dac7f0e857e2246c
         | 14 => 0x6b41197c4f0abed8256c3
         | 15 => 0x757658b6af95defb892
         | 16 => 0x7f14fab92830b5e25
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x149dd49dab1fb0a5189e12b803776de33f2445148f788e41
         | 1 => 0x3220b3cf2f4acd4e2497f62a18815b4e35a2e17a1840dc
         | 2 => 0x64d81366ddc9c0bdc113b3643e121103a257028fce41
         | 3 => 0xb1f8f6223cd3119636223f0472b988c040d93ea8b6
         | 4 => 0x11cae480958df8a870b6f32f11910e3f5e1798381
         | 5 => 0x1a54a438b7363d15a0560755d2387a6f44d55b9
         | 6 => 0x24974b173204ee6c62b24f33bac5773275f41
         | 7 => 0x304eca854a09c9e09c06ee62db693b56c61
         | 8 => 0x3d2689187e6a99ec2912eaa21c6a24e87
         | 9 => 0x4ac51276cca7a821df7d3871e488885
         | 10 => 0x58d42f69fe9989664a0be68cbc9ff
         | 11 => 0x6705af9d99dad0cce0d8ba7a243
         | 12 => 0x7515b72ec797b659642bf12a8
         | 13 => 0x82cb659d19c61895f50985e
         | 14 => 0x8ff87f4677f883e46592b
         | 15 => 0x9c788faa7f8dd1eb6e7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x315c20c61a0ebd07efd75aaaae559b3ebf1c42922ec9455c
         | 1 => 0x67c36e9e714e4aeba54585503cb1acc4d636ff3d302ccc
         | 2 => 0xbc9b1faa7a0fc1cacb0c5930266b1c6fa3d985f1a8d0
         | 3 => 0x134a116d1545b6e7d58da935057d9fae8caa7cae1c6
         | 4 => 0x1d1ab55610735c3a4ffe0548ea8f32d847a58923f
         | 5 => 0x2924314c5b4f886e0d8e65e5a27998d671cad27
         | 6 => 0x372393b5836209ae978497ee151494dd16831
         | 7 => 0x46ba11647d5e68e3a447c8b225c436faa2c
         | 8 => 0x577c4904c0943ab0d8a361c9aeaf0aef8
         | 9 => 0x68fdfff4d2dd3afbe3efbb120562dda
         | 10 => 0x7ad9cf1cfeed6882a8ba27f788016
         | 11 => 0x8cb567004d2c39510700ee2ee72
         | 12 => 0x9e43616fed57dc4222b596cde
         | 13 => 0xaf437fdbf05b2dd6eb29677
         | 14 => 0xbf81feac30994fd6236fe
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x65a557a6eae17dd9818b2f02c2bd4a8f2c10a9dcc7fa68b2
         | 1 => 0xc0efac886ea17d5c046ceefb8e8a29cb3aaab470eb46e1
         | 2 => 0x145a6b12d53da65e23e3948224be1e03825c9bc6b8fbc
         | 3 => 0x1f78c5cbd71e7ed1f7e1f3a86b3379ec69b147c2394
         | 4 => 0x2d6b02bf00c42d481835e1c76b1fce804968be5bd
         | 5 => 0x3df7e44ee5a6f0d8a9588f89c705c91dc34a0ab
         | 6 => 0x50badc66c85eb2592f6483cea34dbc00bc062
         | 7 => 0x6536b04cbbf7fb6396b55977fbf37a11941
         | 8 => 0x7ae5cbceb688fc86b8ff508a418285d83
         | 9 => 0x91460e5aa1eb12ea02e4ded805190a0
         | 10 => 0xa7e01eba78e3a23ed85d7c7cc8240
         | 11 => 0xbe4b37c85b90f0284f9bd526928
         | 12 => 0xd42e83c5a85403d1b2072e2db
         | 13 => 0xe940efad37fce25c69cfe36
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xbea84de942543638c2697cd75abf1147b3ea91cc0e1035d9
         | 1 => 0x14efe73bc2813146a7b61275fe31d8a22f4edcb88081250
         | 2 => 0x215c14f3353daaf43927c0295356ec600427aef0de4db
         | 3 => 0x315207c6534ea91fbc771a254ea1dcc635aa98adec4
         | 4 => 0x44ae06187365631578c3f5e82481f99e6e46b30e4
         | 5 => 0x5b0e39c15968add9b48714a4bbac5a0d6c4f276
         | 6 => 0x73e6be8587832e28cbe84669832ec3f3f42db
         | 7 => 0x8e96e5f617edcec3e8430bf4e7a2a8989c7
         | 8 => 0xaa7a7bbe1bee82958b4f9da0f38adff6e
         | 9 => 0xc6f5a194eef92c82edab7d076c99092
         | 10 => 0xe37bce5647eba52f01da3a2fd3e29
         | 11 => 0xff93237cd80949fd3bda9a75b26
         | 12 => 0x11ad54bf3b43af406c086b8cdf
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x14f7e83b002b4f8083c0e30747b450d51194ad9b61461de3b
         | 1 => 0x22a79f92befebf4e75e30ac2d3c1eed318849feac33da4d
         | 2 => 0x34b2bb17d1cf6fc278aec787647d49bdff54ddb1fc7d3
         | 3 => 0x4b17fe98daeff1b5ae4fa852366f87e7e5c881b5a97
         | 4 => 0x65851838fd68f2bd2fdafae31b736ff5f813d9392
         | 5 => 0x836720a6558f7ff3c440d804b1b2872135d1d61
         | 6 => 0xa40391423f98b85dd2fd4c6d80317f2deddd6
         | 7 => 0xc68ff3b83fa22c4cb67177df1faebf572e8
         | 8 => 0xea4401c1676951afc7047bcd9f7be12ac
         | 9 => 0x10e6588216de4c7172f2a9a811694531
         | 10 => 0x1324f0a04a47980e27d36976ce4bfe
         | 11 => 0x1557293ebee7d70c7b0d929181b8
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x28cbcda4e0be745a337ed7dd1336afc1a8604abda8b
         | 3 => 0x49f072997b6f4df31253d3e8099bbf350fa8dada22
         | 4 => 0x2b12fe561045d42f9c871f2072d2fb0b368575bd4
         | 5 => 0xd652f95fc1c9fb6bda513e76d26cdd58bfab725
         | 6 => 0x2b9add7d939706d7e98914715b525e4102228d
         | 7 => 0x6867a37e57ae188dd37c4208498edd9fb3b9
         | 8 => 0xca7c41c12dfee20e8aedae4a1ffe39002e
         | 9 => 0x1530ed14ad9778be8ab13a8f1b5071019
         | 10 => 0x1feda29813c9dc8bdcb5f0e54b95316
         | 11 => 0x2c7c7b530bb8d98c81bb6a4dece91
         | 12 => 0x3a675ef78b8971610e07e39b117
         | 13 => 0x49354835a7c639f88822d941c
         | 14 => 0x58754c660ffe9cf951ec57f
         | 15 => 0x67c4643fe952d9e4c62fe
         | 16 => 0x76cfa3dc2531a3c8f61
         | 17 => 0x8554433f4d293a74a
         | 18 => 0x931e730daac3276
         | 19 => 0xa007a17ce3d36
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3bb0ca66e9656f4d84d4d66479beb8cc8a49baace44fb89
         | 1 => 0xd9dc9b5fc6d6ec046fda9a3721f512699012d92890aaf8
         | 2 => 0x65455dc3aa3e37bb849a03216b612f580d091b589d16d
         | 3 => 0x17fc6a3e1f9ed75958b5b4468dfe64e839c0272458d3
         | 4 => 0x412d32a280a0b3cf3053fa9fa01c469a02e2a43881
         | 5 => 0x8e38a90fc467fc97f778ffbbe931b8cf246bf493
         | 6 => 0x1073ca9c01c78c55a2c06a9cc4ff549f93c0dc3
         | 7 => 0x1ae3a933e0f8a4b7e70ed4d3a164275c15f0d
         | 8 => 0x27fe63abf4a9b0699c6d64681264e61fb57
         | 9 => 0x3757b2ee81d5c0d997b668884e2402ef6
         | 10 => 0x48685a5322c2dbc7bc89602c53bdb31
         | 11 => 0x5aa3747811ee89cb1a946b7711e09
         | 12 => 0x6d83e2de0e38fcea06ba7297010
         | 13 => 0x80937d251c6fa7a86e90f50a4
         | 14 => 0x936dfb18ebed096a812cb00
         | 15 => 0xa5c1407a7eb71f8d1594a
         | 16 => 0xb74c37ab4506939b24d
         | 17 => 0xc7dcfe2d554326155
         | 18 => 0xd74ed8164c5494d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2bb4d03db88abf722b2bb5b9ff3a251fe9aeb8893a1f0dc5f
         | 1 => 0xdb871049553c67d575f42a937c7d99d9a631ef7e085d25a
         | 2 => 0x2b5277bf2cf2cedc583b8f7a047892818c532e4858daf3
         | 3 => 0x67bce6e58ae847ff3494effeafefc5aa3c3171e5c064
         | 4 => 0xcf3e502a59c12cea03cbcd561732cee0566a7f2921
         | 5 => 0x16a96652728dc04738276484390e77f1d226338d6
         | 6 => 0x23c7be9b687bfad2f5c376a296f7400e033cd12
         | 7 => 0x341c1c5d583df964a744aad08f4192c679386
         | 8 => 0x4730177dc2f1c8e727b57d0c20f8907442e
         | 9 => 0x5c68c2565f1fc7caa5e8f28a551d86b38
         | 10 => 0x73200604a87baa846b199fcded29778
         | 11 => 0x8ab5b55597841472407d5b5e6484c
         | 12 => 0xa299507ef35f1803cc13b8860b8
         | 13 => 0xba4e7b6f6698d31da2f391fa0
         | 14 => 0xd16e0ce600e0c5c81da78e8
         | 15 => 0xe7a526e4df6b8e0b82a29
         | 16 => 0xfcb3510c0f85e789f84
         | 17 => 0x110682f3195f45b153
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1158ad4a6b60cd22af5007501a5b47af3a3a7876caa06b6d95
         | 1 => 0x3567d598300c0431a70ec4abc348a89eeff1744302fa02ec
         | 2 => 0x7d785758ac884e97e786aa90bd262cd05ffd4237a4bd41
         | 3 => 0xf75b5526abba27537601b4199a2af47b75b6a0c63f04
         | 4 => 0x1adfadebedbb102648754e277db7201af2179b3f34b
         | 5 => 0x2a6489ef56f4218928f67274895d58339978d43c8
         | 6 => 0x3de717cdc7fb744e1bae40e499b2297f406d974
         | 7 => 0x54f21271177f8c1ceead39c6f51a49f8f425d
         | 8 => 0x6ed955ca2ff897ae25df8846f287a130ef1
         | 9 => 0x8ad91b9b6f7959cc10cf69fe59d1428cb
         | 10 => 0xa82d24e030696fc40724fccceb1205e
         | 11 => 0xc61f4445ead42c5c553f8a6d230c8
         | 12 => 0xe40f0320e1964262fd448b09501
         | 13 => 0x1017485fa4fec7b178211141e4
         | 14 => 0x11de081d3445e89139b063de
         | 15 => 0x138fa91dee9be31b86adbf
         | 16 => 0x1527ec9b1f75f70004bb
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3728a9aad065e07fd2c04c72714836568fa881bc919cf80bec
         | 1 => 0x861a35729c58c12a95fde92262652177a8ca0657d72f210f
         | 2 => 0x10dbb4861842381a617cc03d883a3ae5601174791e0871a
         | 3 => 0x1dbecd12f0855f8a97e63b8dfa205fee309c4a8e44001
         | 4 => 0x2f916ccf21abc6724e637ac3bcfc8a8997c0b57591e
         | 5 => 0x4660168f8b59503af9975c59c21d51c21a6a9b505
         | 6 => 0x61c539a48dd67991cab9318281ecbe376ddb138
         | 7 => 0x8109c238765cdd9f26bc3e6d2d405e86b24c2
         | 8 => 0xa34aa9eed07cb7a2f21b277010a47a4e3f0
         | 9 => 0xc79845cadd37836d392cc5e5d5ea516aa
         | 10 => 0xed0be9b8b23dd28d3ec9270d9c884af
         | 11 => 0x112d4ac07b58f646a7ce31c28c7cc2
         | 12 => 0x1383d7fb7266f736112a0a868463
         | 13 => 0x15caee3e9ae2026494f984fc81
         | 14 => 0x17fadeeac8c40b8541ee8802
         | 15 => 0x1a0d9f00e4da4f3d4c2523
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x840d7539f122799ca7a132f32858c030b6e6d770267574c188
         | 1 => 0x1158f4b7be3d5d79727df5c4a5e4c753474db170d9a6ebd96
         | 2 => 0x1f8683cb9da21b3012926ff317b755f03b3a933e81ca6da
         | 3 => 0x3393432a2c267668634ff981d6cb261cd6a3f62a1f1be
         | 4 => 0x4dcc5553a72ee716077a062c67c4db25ae21270ffdf
         | 5 => 0x6df18dbac64d1ddeb14947586ce3737cd443e86b0
         | 6 => 0x934e77f08148d5e40df44d0af9710600c674bc3
         | 7 => 0xbce46dc93311b80e3adfe7f5972910018c504
         | 8 => 0xe993832b09c95b3342bc4b2fe34fbe018f1
         | 9 => 0x11839f0b2e11d3c3ca9f68f1dfca2f10d3
         | 10 => 0x147c8932ee08bc997627f1e77f1641e0
         | 11 => 0x1774e4564daf544c55a4e73943589f
         | 12 => 0x1a5fcabe0e850f701f9e4e4c65da
         | 13 => 0x1d328ca1d6697750b21897fdd7
         | 14 => 0x1fe492500829cf4e5e3018d6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x10fe91ab29cc553948d3465f6df0919a5eeb9083e8a9bebffb5
         | 1 => 0x2040853e9a0fdfa40cc67a06e0111ef573bbbb2fc2fa024ba
         | 2 => 0x366ceeb0d9928ac095664b1c0dc86d0b66a2a1dd4cb611c
         | 3 => 0x5422f6f4039541015eeb081a0d3eb043c29f9b581e5da
         | 4 => 0x79635c836e37dbe49d33dc3786797c250a379a6a139
         | 5 => 0xa59334167106cdc0aca8f5bfb2fae564e9c901843
         | 6 => 0xd7a3fa05adb6f8404542b7b601ded9d9046d41e
         | 7 => 0x10e45977e7d33ef4728eca0e901e878c12853e
         | 8 => 0x148121f81b3236374810ada8fdb23292a4fa
         | 9 => 0x183ad5eb0bcca1f7579dcece7e15a04b9d
         | 10 => 0x1bfd866d62e92d28c952c9a7ce58cbd8
         | 11 => 0x1fb7ba4c6ff14ffa461d482b1e25e9
         | 12 => 0x235aa6be761051e878e487d592b9
         | 13 => 0x26da26a34caf1bcdaaeb446ccc
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1fdf96f3e4025505ee527c7f503b53cf64866aeb06c2a1ec5c1
         | 1 => 0x37fe10f84e7e3691b357181fc6dbdefca4ebf97b8037fd52f
         | 2 => 0x5931aad2ae88b31a734f9db15c4c90f92c36d05e779f596
         | 3 => 0x83d5beee7d69778496517b04b41ffb76327825a3e6a68
         | 4 => 0xb78875977e46a59d89ee6e212773f6b2c7ba557adc6
         | 5 => 0xf34202e12bfb0baa5455116e2f1971d919fe3f8ed
         | 6 => 0x1358a8947a72e63effcb5e7c39a18e62fc19957e
         | 7 => 0x17cb3208d40c36c44a5f1f1c6652b442193d53
         | 8 => 0x1c7041102100028cf43bf048bc9138dae26c
         | 9 => 0x212dc8405500278343cee0eb0c1e701b79
         | 10 => 0x25ec526d83bc0bfd5870864b83c1a2f6
         | 11 => 0x2a978fc48ff81ae42142d5e776314e
         | 12 => 0x2f1e796cea777dce4535f8eac900
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3814b0cc859f115d981d17b5b519415d44a90eb08d1c1baf5af
         | 1 => 0x5caaa77a6c58967b41ada89c4c91bbbf1e8fc0f64c6743819
         | 2 => 0x8ce1888bbbacd11a7c504c48fc530e7bc1c4999e196f187
         | 3 => 0xc8b3354cbf7fdf4f1872e623572d31f858981c22f64a9
         | 4 => 0x10f40bc5aa56c28e22994852b8e5c7663be9ea1ec6ba
         | 5 => 0x15efecac2e63c70a690f3e7a2bf816d9a705c1290c
         | 6 => 0x1b5f8ad6b21d25eb84e9c4551dae9ebdd20a2029
         | 7 => 0x2120fcbd25f711199717b60b41e147514fcd71
         | 8 => 0x2712c265f88dd94ee20af1d7b411e241926f
         | 9 => 0x2d15c119c982ad3fa5ab588e5572f83e8a
         | 10 => 0x330e5dc651d2cd7fb41cd6b7c2a4bf24
         | 11 => 0x38e4f3e28ab9d5bdec777804345552
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x6d2e6e4fcf3987294aeb7193ff2db33e5ca73aae05569
         | 3 => 0xc61908416f2ae4dc873a46b7dec52d6a7f7e11016f15
         | 4 => 0x7318ba6c57d372a0d6d0996726278ec27de68580b83
         | 5 => 0x23a4238e065cb54f40adad97ed072e436d49d0d9c0
         | 6 => 0x7376ec68239875f7cce94ea80e237ccf5f4829de
         | 7 => 0x11317d0157db26e37f44301b80c7de108377563
         | 8 => 0x2131728b34462e3f8be90a821db64e199279a
         | 9 => 0x375b2e8fabfd5b3fc0ef838dd0dbc346833
         | 10 => 0x531b1eb44f1b27739e6b7457cbccb0569
         | 11 => 0x736d20adfdd400c5e3b7ab393530c6e
         | 12 => 0x971be7bb68d5cc7f2a11983ed9cae
         | 13 => 0xbcee44eee713d3785a27aa34f27
         | 14 => 0xe3c2b8decc58ccd0e8b53fb03
         | 15 => 0x10a9d7876055421d73a6d107
         | 16 => 0x130ad617707fa06b95ac35
         | 17 => 0x1554b78edfc76de17923
         | 18 => 0x177f77a7be88cc7ddc
         | 19 => 0x19853186f68bf935
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x9f4cb2c33e0cf71336b37665314907b8a5377e4f0c0634052
         | 1 => 0x24784c6eb535be35c1260803ba7594b438b54242167d8098a
         | 2 => 0x10edd31c9b5e00d842ffd7739988c545e46056a892434144
         | 3 => 0x3fe1aaa0770658586e7e3d9d74139228c78e9635af06d4
         | 4 => 0xacd2495d643778bc0c4008d60e1ce05bf00ff0622a88
         | 5 => 0x17783b350b375198b9e5a4add0184a3571ab07f7988
         | 6 => 0x2b4331ae4c3a246e8be61c2c561b2e2d5ace343d2
         | 7 => 0x466fe4c21731355d8d604681a72283622af81c1
         | 8 => 0x6865ae00624725a509aaef4d9f65f1fce8d08
         | 9 => 0x90009b976222e33890ac67b97f41e62d54b
         | 10 => 0xbbdc3a1d60d0675e86bab6fd85b281978
         | 11 => 0xea8a2ecf9de982e1135f32331c47aba
         | 12 => 0x11ab3e8c53b7827c3fc076bc278240
         | 13 => 0x14b2c1323e387b8fec3fa8161c3a
         | 14 => 0x17af521dc4ec6e33ffc75b41f8
         | 15 => 0x1a94150b0741798aad76efa0
         | 16 => 0x1d56f1df3f7a0df2ef7a32
         | 17 => 0x1ff04305974f416b1205
         | 18 => 0x225a7cc45795f9950d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x751308ffca909bae13545fd6a2e1b8a02cae036dbc370a16f48
         | 1 => 0x24b1412219a6ff1f70b1f80d55d94ff00eb976d1c0594dd8ba
         | 2 => 0x736654fefe0a528fb60c4ead9b5e9ea70116f36bb8a383e5
         | 3 => 0x113206fac62c8d55c7700e1b436bf0d88b9c6afc6467c30
         | 4 => 0x2235ac66af69501f480d23cabc85656b1655c660b2375
         | 5 => 0x3b9ea7d6a628f4426af5e739820959775347a2bb72e
         | 6 => 0x5dca63685fa3985519d7c60e493acdb931a595619
         | 7 => 0x88224d813de1b61df02977f8c98dd59e99a53dc
         | 8 => 0xb96527cd57a2eb32ec8e2312d625c059b7909
         | 9 => 0xeff91adfcd09be849e63d9b06df66ecb39f
         | 10 => 0x12a2d270e75af907ae6193b7e19c800651
         | 11 => 0x166643e6fe48bdcbc32aa0c98f3a2143
         | 12 => 0x1a32d38c0ab6472ce8549fcc2918ee
         | 13 => 0x1df4d29b57a46b0b598ff1c17c8f
         | 14 => 0x219c124c767a9159a99ac4bc2b
         | 15 => 0x251bb2c948f0514ebc441ecc
         | 16 => 0x2869cc8f9ccc2febdbd0af
         | 17 => 0x2b7f0c790cdb9cb40948
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2e683d8859fb8c3af0ab325e9d914acc63c9f82211606d6371f4
         | 1 => 0x8e64cbabdf668752097d8ce91dd1f25cbf98bb7f43337654c7
         | 2 => 0x14d23a1dabca7d7a0c6ee12464848ceff89628ac2ed93b347
         | 3 => 0x28e0c4ba916566b9c2e32b42cf3ddcd755c67da3d161d88
         | 4 => 0x46c876d3fcb9f98ad6c9e5237deb8b311646faaeab60a
         | 5 => 0x6f4176679156932161be220df6aef07725ea86f1336
         | 6 => 0xa1e95b5994cbc722e8fd68ab1746ffbb1a2553a9c
         | 7 => 0xdd7d0f75c2ea8570a92de92110b41d7d62b7fda
         | 8 => 0x12031d0f6db54ad477b5db40131ffc491cbdc6
         | 9 => 0x16806a5567a8227787be13702d1860b1c11b
         | 10 => 0x1b2ff6ce56c442654f38842302d7278c4a
         | 11 => 0x1ff491289ac1dc54928ce0ac77007b0d
         | 12 => 0x24b4bd81d54c028b6c2c648a613e80
         | 13 => 0x295b18c6fb9b92d847b5664e63ab
         | 14 => 0x2dd6471c7b4cdaac26bbfd0ae6
         | 15 => 0x3218a36ebbaf7e0ee011f409
         | 16 => 0x3617d307ce8b3a5b4fe6f1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x93388beba20f0fe6646f27734a9e156aa57e13cd7ac7b550fb26
         | 1 => 0x164924dd327bb391004326ecfde6b80033e88ddc883361042a7
         | 2 => 0x2ca48be535711ff799e51b879d76e4a1a6bdc0e693d7fe35f
         | 3 => 0x4e761b7f9698960e6b93c4922394c242a04073a92a3be95
         | 4 => 0x7d04104da4d172ac747ac3c3e527968a7745868473337
         | 5 => 0xb85409bb01342d762d5b616264fe63479f08f72e0fd
         | 6 => 0xff459d7df34f9b02e0c1f4b214f9c5e105d1ecf70
         | 7 => 0x14feb8511cba0defc15116c78618cf2842db8bf4
         | 8 => 0x1a7eed79d33c42c2f5167b90885b788ff8b5d9
         | 9 => 0x204dfcd9ca560ab37fa6ac7921617f01a1a4
         | 10 => 0x2646c570e5fb7bd7d48ef884020c3f392f
         | 11 => 0x2c47f618106a21643c4e28d7656b941b
         | 12 => 0x3234efc7adf511b2e2baf28263ceb1
         | 13 => 0x37f5f5a2e9e93159f97308a8b8ed
         | 14 => 0x3d77f4d49c08b5c6dbfd928f64
         | 15 => 0x42ac16feaf735cac0e30e3f8
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x15f9be6cddb8afc0eec4f5b6ecfccb39cdf56d8331dd76eef9331
         | 1 => 0x2e0374cb836562d52a9f1f605118a25f8f0d7c4d2e9e42f81cc
         | 2 => 0x534b0db7449237c4da944c61dfc42310031ef25b189f42e13
         | 3 => 0x87c2b1255c6fd0a00f237f7528cb1d8734fe06d93d3b3fc
         | 4 => 0xcc13de8e2023aa28b87c268664cec265126b6ccd250b8
         | 5 => 0x11f787a49764b72b9ce5794424d6f2c701b92f914056
         | 6 => 0x1800219e99a6f715b9ad738c93e50d1a6e4e549345
         | 7 => 0x1eb0b0b43e92286cd7a3b23dd4fe250e75251682
         | 8 => 0x25da1416680baa0abfb6e172695eb3c67edf2e
         | 9 => 0x2d4d69dbe9de8f9bdaadab031e28cae857ca
         | 10 => 0x34df410aa4ee318de702124a40b4b02b5c
         | 11 => 0x3c694e86788a241062f96dbb7bf74e0c
         | 12 => 0x43cb165975e73ec231bf1a6bb888d8
         | 13 => 0x4ae9ec714008671bbe16ce1926ce
         | 14 => 0x51b096037490a0730c68b1e899
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x2d25be254e425fba85109c78559a42f90ff07bd9aa0cf4a08b745
         | 1 => 0x555bb159475b629da8f7d08a2773301483a829a16a79d9ad983
         | 2 => 0x8f80cb11ce22367d911442c58fe95868bd95d67fb0efdc1fa
         | 3 => 0xdd0e92385adc8e4e016c1a8490725279c11a07585c5684b
         | 4 => 0x13de0bf4ee5476ecf3bde3ef6a606d142b4662203ea4b0
         | 5 => 0x1b041e74dc30e4c993043fbd73c2ed09a19928004c6a
         | 6 => 0x231599c9904c35f4f89ebea7a91afc671ff5e9fa67
         | 7 => 0x2bdb1129147cef0f6c0da4bbd3ead7add0986022
         | 8 => 0x351a45ce55ec69daa7a0ecdf947ecf9bb40bba
         | 9 => 0x3e9b25a7ebe0f2e49beacbb20861881e25a3
         | 10 => 0x482acddb80242624a214fbd4b85318d080
         | 11 => 0x519d0627bd7100d0aee55cf9e80fe89e
         | 12 => 0x5accb3299ad8ed52ee184e95e195ab
         | 13 => 0x639ba66570ba3ba32fa0167794a5
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x547e9e2eedc9564a84190b755a9bddbb81dda7237504f80d9a5e9
         | 1 => 0x93e35cfa324be63e010ef34905bdbbdc147b4b19755d5fe9402
         | 2 => 0xeabc411c6fe49d8251ebf3eda6a148fe4ba100da6a9da497b
         | 3 => 0x159c855b4d6554d852cfd603b515db3e87f69ffcce8601f6
         | 4 => 0x1dfdc729f4fdce3bb6eb49181bac868320c54ed4bcab18
         | 5 => 0x27a25d56b610868a8533c1cb92735cc9aae461bce785
         | 6 => 0x324bb8ab3336cd10bc3965a8c03f50cd55ff2812f8
         | 7 => 0x3db34288279080b55ca057142341b637f667dfce
         | 8 => 0x4991c82fdfca4c41aecc86a1bb90ef5e1a2940
         | 9 => 0x55a472a27a9c766c43983159651966eca779
         | 10 => 0x61af9b193e96a5462124f5be7e895e45b5
         | 11 => 0x6d800c6a4d2a9ca4d4a488f283d3cbd6
         | 12 => 0x78eb3b28e208c784e393bf7899c0d1
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x945e7653f1fa8562b0a74d113c2f18d1db3afc732b0ef608483a1
         | 1 => 0xf44a0e678d36869af8af41294115b905fbae818a1956157f56f
         | 2 => 0x1721d7a129de0723054ad25ea9690e7002935866ace6d88692
         | 3 => 0x20d902a9f819f6a92d1a7998325c068957aff66bba8bc854
         | 4 => 0x2c42c0c8a07f2a42ceb9890aa7e7eb0dc713ebd359a41f
         | 5 => 0x391c7866a56f33987cadf647db9cdf2648e11574d6e1
         | 6 => 0x471380c06f1d77d4e2d7b2042a6391fc26e24ccb10
         | 7 => 0x55cf75f2db969216bfea3f9112cfe5a609c8abef
         | 8 => 0x64f9f11762ea16e5fdeee64b12ffd6fe179827
         | 9 => 0x744375185ebd15a5fd76c3107672477d6469
         | 10 => 0x83661154a43d2e52003944b898aa5566ef
         | 11 => 0x92266376b375c52716c67100bdf55118
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x11acb07ebf2e7ab20210a18d2013e5929aa91c94243369bc
         | 3 => 0x203e60655c65223f67a199f5afd8b130c128680c106690d
         | 4 => 0x1277fd784b774573ddea5bd181c9543b830270ca2a9455
         | 5 => 0x5a64ec60edcd4d96809553d78d7b7a9a57cce6a63533
         | 6 => 0x121dfd303ba21913166fffb15233399d5dedf3d070f
         | 7 => 0x2ac9728ec1d8187566076570c83711f0a461adbb1
         | 8 => 0x51fb3a146b332e325d6a65fdea4de31031b6165
         | 9 => 0x87d2b7a3040d716b77aff8c2ac4285bbb9151
         | 10 => 0xcabb344e5bd1d23bcd5298ea307b9157f6e
         | 11 => 0x1181f4f70156a2a4edcd67a8806db89b13
         | 12 => 0x16d03a886981ff741d781a6e5baea926
         | 13 => 0x1c6721540169cd6015a790de588e67
         | 14 => 0x221b8a8a29d100c8582ccf52ed47
         | 15 => 0x27c87eceb0f4433bd463ac6380
         | 16 => 0x2d4fbc0cc3655190543d3d7e
         | 17 => 0x32997b9805666db0b41891
         | 18 => 0x3793d1c874953ba7cf66
         | 19 => 0x3c31e40f01c7d34800
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1d53bff047419a56ab4cd7c573b8c02ca424c50b9ea866b6e50a
         | 1 => 0x627dc4a5d7ef2a05d79737884a074eba47ab4ba0d87a741de89
         | 2 => 0x2c077b46e6431a27b428b33765229543f2330cfa087c2942a5
         | 3 => 0xa353ebeed3f74464f4c1903c511d1536be26c06b4c439ce5
         | 4 => 0x1b4a6225129a6b83232ce977e6d417c8ddb8945c5153935
         | 5 => 0x3abea8ccb443acba74d44027d1afd224c4fcce50a452b
         | 6 => 0x6b6f23e94f1fc0aca4a152c1c5b83d147a460e1167b
         | 7 => 0xadb8d44996166a93bc1c40d7f976bac582cb9601d
         | 8 => 0xffed0441fd3d3152a0db70c980992916cc14827
         | 9 => 0x15f1ccd9eca1e88db5cc721175d20b86330677
         | 10 => 0x1c7d157610f28933bb13f7bd97d2fcf4cfbe
         | 11 => 0x2368e191c6c2085051a2788bb902378319
         | 12 => 0x2a81e5d7d8f44443a7e98661f574b196
         | 13 => 0x319bb1d8e8bc723e1b100f7026154f
         | 14 => 0x3891704a0eccca584bfe6faaa709
         | 15 => 0x3f45b6961a4359350754ce404d
         | 16 => 0x45a1d94cc36d9bea39387143
         | 17 => 0x4b950e6578ccd719b17504
         | 18 => 0x51138723991380a4309b
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x13d53f6bb4f311c05f75e25d30c79cb6b294e701c0d53fe516cbbd
         | 1 => 0x5fcd10574a5c062a112c5bc00d7a86e746090cd554a968018968
         | 2 => 0x127abc3d6b6cc25fef604b76d18689bb4741790b3a5c9990e1a
         | 3 => 0x2b7fb185339f5ddcd348417246fbb1f9cb232deb653698cb9
         | 4 => 0x55b3780e68b4e7c04db337d2bfd4339b36f7f0cd10fcde7
         | 5 => 0x942c708d11aaea38246e44a16ddee53f33a6d7aefcc6e
         | 6 => 0xe783e5bf234e5a7cc033d5a7cdb579bda1421fffd10
         | 7 => 0x14e06e10e14af649c87ea9d89ef1400d3ef83673f3
         | 8 => 0x1c476162afdefd6a59ab1fea5cdd3147e60d7feb
         | 9 => 0x246d2265697d01e98d7dded98bfe11244f51d2
         | 10 => 0x2d0f93124508e9fd4385170e7fffbd3c4483
         | 11 => 0x35f0b2260ebcf5143be66c55c1cf3d008b
         | 12 => 0x3ed9ec3487103035ce6a2bdc1dcaa2a5
         | 13 => 0x479d62ff5a20c9bc0845915f9c4b65
         | 14 => 0x5015f6505c6f3efabf835dcef0e9
         | 15 => 0x5826a0a9380d6d5eed786a0736
         | 16 => 0x5fb98640dda9b175140131b7
         | 17 => 0x66beee59efb6fe24cab546
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x7931cd5bd7d65d8b0a9d4fa92bce06eeca630dd998abacf5d01453
         | 1 => 0x16ceaac95d7c9d6c207bc3686c0b0be875dd0882925db46ab7558
         | 2 => 0x34b317a598a797c36748c6110515c19bdc05c90bff7c7203d68
         | 3 => 0x667b543454f53519af6acfa2f571c9219aa6d5044b0962f5f
         | 4 => 0xb012248af320557c3ad27b930c60669653761e60c64732b
         | 5 => 0x112e5728b8f5b73da6d11d155fa8ca9f3337095a3ca2d3
         | 6 => 0x18db330e86b538520ee9dcc41262519583a82667d836
         | 7 => 0x21d2778003199c45b07a1a2a3ce062d387323291be
         | 8 => 0x2bcbde62e80c57ce8aa17b14615b1f623034ca23
         | 9 => 0x367888c70b104587bbebc23d8260895034859d
         | 10 => 0x418bbb261a5ca0c650c376e32f6c26a3b71b
         | 11 => 0x4cc0024ad238b4d37403a0527944e58d76
         | 12 => 0x57d9a074f741fa1fdf3a914cb3162598
         | 13 => 0x62a731e7a4d172dea460a941425272
         | 14 => 0x6d0146a93cffdfbcc50df9d46c51
         | 15 => 0x76c9742deb93e7854cfa241cd3
         | 16 => 0x7fe930e6edb195dc5c62cdbd
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x17a0cfa0e64e37503334e1d44a2f49068578918d35687757551c8e5
         | 1 => 0x38812899c2745a806f4f68b1edc6febd376c99ee318fd16c38b56
         | 2 => 0x701ba5465da19f054da39252c0e19cfa40f80b4e230920f4aa3
         | 3 => 0xc37ca7550e8132c583db2e6710d3056ab595d93bf63e5092a
         | 4 => 0x135628d842bc490db6dc9e9d6d9939a45f7080844c16169f
         | 5 => 0x1c577db17c82c082ae13ca8c3533f666a420af52fa95db
         | 6 => 0x270a7915237736dc96220dc7d49b13a09354d2cb8d9f
         | 7 => 0x332048a4d1e8598ee2eede2c40010fd995acb29275
         | 8 => 0x403bfd0412f323334601148eb2eba5e32726d4c4
         | 9 => 0x4dfeae037c20b054724fc606bd1ca69e73439a
         | 10 => 0x5c0f6a3248b4a12a3c3ba581a41e28636d6a
         | 11 => 0x6a1f8c17f0ee4ba4366f1b4dbbf9a1b4bc
         | 12 => 0x77ec7d615e77475f714a4f537137d414
         | 13 => 0x853fdaef886d17bf5373b3ec70bc8c
         | 14 => 0x91eeaf92536b83c86d6380776662
         | 15 => 0x9dd83ec49231b1a165cc24c319
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x37dec2e2ab53245d6630c142d12450c37bd96982db81072f45cfbba
         | 1 => 0x73d4175eccc2cf411cf7016b0e39dca062aa1edc62e02e5260a51
         | 2 => 0xcffc05b46718d907b08ab2a20f139a4c6981340565c2c84d577
         | 3 => 0x150aa6abb8892c6601c6919c6ec6aa57fee0a62570b98f014a
         | 4 => 0x1f7071c3fb1d7a201ec3f2b771ff470fce9272019a6f327b
         | 5 => 0x2c0bf9def6a712750d7721636888e1fab2e27ef85de487
         | 6 => 0x3a8c8629839c026661a718765850a07a21bcf44505ce
         | 7 => 0x4a87af5d31fbaf0d84ec88c7b093f20b8878f5f2c4
         | 8 => 0x5b89b8660e58e51d3f22990e6e57bde3518bff16
         | 9 => 0x6d21752d58aff1c6b74c916f870f417bea0943
         | 10 => 0x7ee797e7eab7f710cbfd1604e397fcbf67bb
         | 11 => 0x90825b967ac31198052622cefd1dc8d7cc
         | 12 => 0xa1a6b35aadb0b812257aa0fac9437b61
         | 13 => 0xb217f68ba335a56b62a4c91f51975d
         | 14 => 0xc1a6bb76e5dadfd23247d34b6e8c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x71fab4fc8d9ed3f64a5049b4eb0d12d7a15c0aa28eeb5e2327c3121
         | 1 => 0xd5b36e7342401e1c4c688835e799c1f5e77646acdd2164cde7c37
         | 2 => 0x164b90f9948d7e7db22ecc0d175d14ac56ec89121875b83d742f
         | 3 => 0x22217cf23e1901edec4ec88585fd9ac679e7f1117a3d870ac2
         | 4 => 0x30ceba283158ca78b283bb822866bd8e787e4f4bee50c00e
         | 5 => 0x4209209f963920008eb897726549692f7a61e8648c87e0
         | 6 => 0x555c86a2b01662ae4c1123e1cc7b4da8e03d2c7608ca
         | 7 => 0x6a3f6668166aa666668456f1ce6086a0c93043dd38
         | 8 => 0x8023f5e96d65162a96655a1b266914c33ccf0efb
         | 9 => 0x9683d6311a033ce3636f2f8d528a45da2e4dc8
         | 10 => 0xace6d1974ff3018a5415761d62b82fa22b3b
         | 11 => 0xc2e5e9068a06596ccd9e2f2ddeda26a395
         | 12 => 0xd82bf318a0cc25c393fd32cb369eb564
         | 13 => 0xec74cbab917b882e9d914478992d3d
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xd4277d4dc9cf87f91af2219586cac6fee6e04b2c6f84dc9924caa0a
         | 1 => 0x1709a754c8ff8e3c5e2accdd631dc68bb494ecb9a3b41c0102ceab
         | 2 => 0x2454e99ef678164e6f2d4d5d4474a7bfd695983d2366a814b19f
         | 3 => 0x35367fdd44c42247de759e8f0248be010f3ec51228af2172f3
         | 4 => 0x4976e5220eba84b86a81c0d91c5271e95a176aa637fa06e3
         | 5 => 0x60a0328da69499d4336c3f45eee586ce94a043e13b3534
         | 6 => 0x7a153a669e2fee6c00444fdac1ebf19180aaad30a347
         | 7 => 0x95288923d4300ae98234e588be797ffe2346394acf
         | 8 => 0xb12e19d9651ebdf063f7b24e429e8c3390e815cf
         | 9 => 0xcd86cb2570d6266ca7b2105751a9cc3e482a3c
         | 10 => 0xe9a690df1b6acb6f2e13c6bc78336ee1cae7
         | 11 => 0x10516e1ab9ca13dd4993ba109e6dc4b4ef6
         | 12 => 0x11f76bcf98bb1439d0d7a07f06a1815c3
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x172da2074869fa6b9440d8f68c5850c27fbde401bb14dccc137193c8
         | 1 => 0x25e8eda3b48c3a88ef7a68538071611416676f0423ae897b7327e7
         | 2 => 0x39189f8c64376fab01cae9ccc7883857a0fab30d8a26c3d87a38
         | 3 => 0x50a4c80958a40ea2ce90490d249a723aecaae8c9577d14984d
         | 4 => 0x6c227d8e5caf88584f52e9447c6c88565553312b1b0ccf0e
         | 5 => 0x8ae7add66b546b19c1fa95dd582d7b7076fef180d4a082
         | 6 => 0xac270cbaaea5542f94c74c5d3f83c6bea37d16ea0adc
         | 7 => 0xcf092d5abf7aff59986662bb01b2b1a5bfa788af0c
         | 8 => 0xf2beb699c8c1ccf75afc4beb1b6951fe10868606
         | 9 => 0x1168b9143e61ff5f0d9b0dd78b9d8a031d53d6c
         | 10 => 0x139cc81ecf9ed7f544501314e92fc32eb4e84
         | 11 => 0x15bf8e794e9c1757ec46350f3344ad3e158
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x30f51aeb004b749d55d652728d327a3a39bbe1a8286f4d3738
         | 3 => 0x50b2180f5310932c8b21f602b8c1eae88b976c4186746af83
         | 4 => 0x2c24e1ed238d2e58ad463a4f33897bba4bd22ccc0ac6fcbe
         | 5 => 0xd233159b40a6552019c43466df0fe637c6cc4074c1b8f0
         | 6 => 0x29295fb92c40bf0eb358db854d908209903d2fddba762
         | 7 => 0x5f51de4556817f359f88d96e3613ea75a1f71637561
         | 8 => 0xb397c928783544fd777d14a17e791fd0370aabfbd
         | 9 => 0x125369042a0961ab9f8959c3fb73bc2b42c3d7ad
         | 10 => 0x1affed982bdb96edee8047b81bd369d4dc4854
         | 11 => 0x24df1cc1bf6c112d7dc366243c36bc14b123
         | 12 => 0x2f88a4ca099d736581b9311121b4652715
         | 13 => 0x3a992940ef23fe5b8abd258882e81a9a
         | 14 => 0x45b974f1bd020bc70e8ab2c598da02
         | 15 => 0x50a15f3e39b0b540cda702cda9dd
         | 16 => 0x5b180e0cdf4d6d11a5916c3c9f
         | 17 => 0x64f2c9dcaf0d88ece575c54b
         | 18 => 0x6e132cf2cb8024a175af62
         | 19 => 0x766525237889103a94a3
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x5063031e0d5310d7ec5a0d3ffecfbdffacfb0d17d553d8410980d5
         | 1 => 0xfcb52843f215fc68e07c1e3d455ebca60d72843ecaca110eb149e
         | 2 => 0x6a145c9ff18ad5e588d448da581cb83a0b08db0bd09e0036aed4
         | 3 => 0x17d993f4310a7bd671fe6b58746543f3089eb281af1cd1c869e
         | 4 => 0x3e69d60efabfc586d6451fc053d0e6abeb86852aeea01b98a
         | 5 => 0x83fb1df8b7869bcb0e675f7ab65cacfaeb9a4e4a4c0ab39
         | 6 => 0xed9e3073fca6c7458dfa3405784005c524a940a51929f
         | 7 => 0x17add9a64de6f2d1ba5bb39c4f2015fe641cabccba14
         | 8 => 0x227120bdc3fa6df34a5d196078434fa178941344fe
         | 9 => 0x2eb431a823ee2c6b142d9f06f17254ce678d8ee8
         | 10 => 0x3bfb89196580d69283976ec21cbe1fc33aa3d5
         | 11 => 0x49d035a4a6d2d74a9c639ffa7c137a15ac85
         | 12 => 0x57c8dfac7f11eb959cee06419e4ae700a1
         | 13 => 0x658d842cecc48f38c58d51319346ca4c
         | 14 => 0x72d7f00a367e9699fd471b40916401
         | 15 => 0x7f727b846a70ee961e677205f51a
         | 16 => 0x8b35fcd7efef572528d5e65864
         | 17 => 0x960782f9cf2b635e5cb3a7b2
         | 18 => 0x9fd625c4dd27f1626e0d5f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x328802c2a1eba47b1835508020a197e09218198fdd5a11672d625ea2
         | 1 => 0xe701877ccd3beaa011bf70745dd2c7e1e221eaf189f33d61dc5e65
         | 2 => 0x2b362b17f58143d71201803613082486cc58d49a19a8c99fe7186
         | 3 => 0x638e52f890d7ca6f76378e4ae68630b532905c5517cca91da79
         | 4 => 0xc0c90c1004938e29965dd2e9c9a340f6c981ee2a802da1734
         | 5 => 0x1485d7b69d856dc6079bd9f4a9fb2f28b4fbe7222ba54296
         | 6 => 0x1fa31c9d3e0609bc20cba0b23dac92fee6ce59c20bd1a2
         | 7 => 0x2d16217bf8155c7d49c5116cc65f1d8aa76fef971091
         | 8 => 0x3c6181b85905e21610f0c1754df86fbfe5fd01eb6b
         | 9 => 0x4cf52e4ffe060ff570f23d901cb72ff88b0f9ad0
         | 10 => 0x5e42ea99dcd98ca4965e22d033e49aa7cc5e10
         | 11 => 0x6fca56b740cc712e443acea64eea340468b3
         | 12 => 0x811e815f7573e7a28a875c1edfece29db4
         | 13 => 0x91e74749baa1c360a3a82f003636b42a
         | 14 => 0xa1e0501fdd1c4bc6d7b03e86ab37de
         | 15 => 0xb0d6e39e9024be7a57e5d00dd3aa
         | 16 => 0xbea756f6fdc1ad9a97d5b9077d
         | 17 => 0xcb3a7d24b66e6cdbfda0d69d
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x127a52cfd0dbcd80673dbd44fb9ac112bfd5150df3fe1cc96d1e58b72
         | 1 => 0x35b41ff611e4ecaedb8be9a9116c7158e1c87c10e7bcb43fd7b01e4
         | 2 => 0x794240d5ec925b7f451501bd81fab6094ade46ea7c22f47f3140d
         | 3 => 0xe79ed8d254d8afc701f4b90a5b8661891718b61fb557aa9bd90
         | 4 => 0x187f127cd6952668e3ecc459e4c9c3b8dea3c2987a8e53f277
         | 5 => 0x25bb79d18321ce62cb05b45393c6d78857f1ae2202418e6d
         | 6 => 0x35eb465ca6dda09320763a4be1bdb2fe2124821412cf7d
         | 7 => 0x488916b716c1de1ebc8347dcfd0dbc14026c4b5907b1
         | 8 => 0x5cee9ee88672cbec63c67efb8a03baf937ffd40067
         | 9 => 0x726f5e5a9c22181294e49054a2430c16aeccebcc
         | 10 => 0x886a1675d130434f37721d01aaa26983ea42a2
         | 11 => 0x9e52178501888973adb7134f93a185f801ad
         | 12 => 0xb3b2c466576d0fd4f44fb059b8584c01ee
         | 13 => 0xc82f8790d4dc26434cbc9d1dc0438e82
         | 14 => 0xdb81df7aa04e99d9560d48443de82c
         | 15 => 0xed7695055d20371f04e5c6ceca83
         | 16 => 0xfdeabe4429fe9b73c7a48964dc
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x384684fdc47cb815a058311937344c8a111f1bb0420bbc6c3bc01de33
         | 1 => 0x830bfd7abc89d3c0c732fd751edd168987b3fee6853b291ad25ea15
         | 2 => 0xff041fc371a4d99cfeb06b9b61d0849d19988da6b8faa7bc7f904
         | 3 => 0x1b5aa4754bb34615cbd9beb5c9ef3385a89e2027baa177f191a5
         | 4 => 0x2ab1be865a198518423b3f5c3e17e560f08e2708f7c2499232
         | 5 => 0x3dcbcf502a5dd06fd1f55ea3c78747086b89ebf95d2893ca
         | 6 => 0x5424efea24d46a7bc27a144c3e5c1afff212a537e9fa95
         | 7 => 0x6d023be5e0b6b8ed464410d94346c62fb1cb4a8610c3
         | 8 => 0x87941adfc372546966b9820844031b88c6c8e35e08
         | 9 => 0xa30f7ce6c8c75e4d21071f47cb90de5261e4282e
         | 10 => 0xbebd121fc658d66bb6b11c279efcfa098ee3e8
         | 11 => 0xda008d49b90d7358913f0ae043490868a82d
         | 12 => 0xf45a91ca92ad7eb1cecbe02c9e0241774b
         | 13 => 0x10d677ff3b287889c40af8d94d418b987
         | 14 => 0x124dcab2961d6fd363299f34809fd3b
         | 15 => 0x13a84f3805efee6e37d465b9f735f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x82e9a8728ad46d56bc1f0ef2f784531ca168f0b17549fc673b8402bdf
         | 1 => 0x1098bf3dc9daa62ba37a64d5d6e98e49f65c9e8449939c2e2b3b46cf
         | 2 => 0x1d4bf90bc24d63a03635d87f40fc7e8fad45a8c5da7025b4758ecb
         | 3 => 0x2ebcf19c7f3e7700bd25945b7904c3822dcbcf66cb0719a261d5
         | 4 => 0x44ef3346ebd2fff24814d9b63aa9a0d77ab7b7185bb3b4d8d7
         | 5 => 0x5f70a61f953e7cc5fde7046e8320fdde93e4b92c25e654db
         | 6 => 0x7d798524b0349c908b6c34c85f695b091e7443843061ef
         | 7 => 0x9e15e5a7ce0f167e3a70a666713ca7d2b09b1b38e0b2
         | 8 => 0xc04903b1ea7c1d9dc9189725e81431929a7ba2fa37
         | 9 => 0xe325357360a50b07b2ae23c8932b332938622a0a
         | 10 => 0x105d945bd356d7ce0824d3a552cd34908f63439
         | 11 => 0x127b5f8f03e70a70f5231be1e8eaeb9b88ec4
         | 12 => 0x1482e8e56b78228da4981803f2541141bf2
         | 13 => 0x166d66edb8f552fc60ce73418426dd63f
         | 14 => 0x1835d84e8c10210c0f43ba4863d3d42
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x107bc804db4e16eb51aa89d5a91cba52b1d1af9123f1e08d70c81d5952
         | 1 => 0x1e541135341ecab2e1f8fe45250c1a8ab07547789c45b4048ef312eb
         | 2 => 0x31d92d23ddd226bfa1bda72478599198f2ec0f57865f32a0a9979f
         | 3 => 0x4b4914645ff2db24e2d874fd16e2545aeaf6ed3e27c34bf3d486
         | 4 => 0x6a59d0fba790ec721f2ed32f9a79f7b7b52c43b7f19bd10c2f
         | 5 => 0x8e46d51b954e73936388f2fe3331a92d48f29cffb32c3564
         | 6 => 0xb5fced3affcf63bc83b00161b0a0ab06160fa3e06ceb02
         | 7 => 0xe048a5484e8783bf62d836904ef92b3632f2632469cd
         | 8 => 0x10bfa2d8743af747d5a6405a0010427b97efba11fde
         | 9 => 0x137fc154eb14c07d481dfb1165827702a55ba4ecf
         | 10 => 0x1635eeeccf269a03b4f631ab55e3e620e009d16
         | 11 => 0x18d5d2cc0d9d775fd55eb692550f79e105f55
         | 12 => 0x1b55a377b619150c163ecb1865117ee9904
         | 13 => 0x1dadeeddd0635a18a31b37591c656eda9
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1e5d400a574754b4a4e5f29b38d3ab7726859032db3e89c889a02f6a25
         | 1 => 0x33e0ab15d744c4a45fa4b7f1d9a6cee28c2195373a785f3c9272b149
         | 2 => 0x50a747b9466bff633c11f35eae620af6c25f49d8517730018753b8
         | 3 => 0x74a29e3710166eed4510fcb4804c8f92b3736489e4559e951280
         | 4 => 0x9f29a0769fb9ccadfe6c6913f75b672ec790eedd0c19e591e6
         | 5 => 0xcf1802c8e901389372fb4f9088020ea7b89e1488cbe305c7
         | 6 => 0x103048b66085075bdb52fa65fe7769c7de686f9981afe20
         | 7 => 0x139735d1c6eafb340619fdd2422b7d18a1fc5426e2ca6
         | 8 => 0x170fa22a0beca1f75ed074a6e2bbe4730099c1b2691
         | 9 => 0x1a85583b388dcedc69c7a5911802e9ab66e9a308c
         | 10 => 0x1de730f01c536bd9824494cfaae2c08b83a0847
         | 11 => 0x2127362528d04dc8fe41ab2b540a13c9d5bf1
         | 12 => 0x243a7b81335a5ee8a5c14dacaa4c40d177b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x349a6dcab52c3b933f721fb883ed2e55507490efb98366572d21a0c586
         | 1 => 0x54bb602751e53bada0b4ed62108f326039e3fa6ccc8e6ceb8c3865ef
         | 2 => 0x7dec79d93e3e5b56c5957184f446a4e88aeb2ef727c3e67c275876
         | 3 => 0xafb9d4f2de887443c25abe78a7dbd72453dea6d2569163ffd924
         | 4 => 0xe906906af7a8a73ee1bbea8ca5e67f6c891fc9d49be3d630ae
         | 5 => 0x1283e16a40a10de0197728571fb5d26b137b104406d57c1aa
         | 6 => 0x16b93b160fb694464a1ea2564e3a3e140945e1917798a22
         | 7 => 0x1b1380964e110f3c88574425e0edae41aed785ed9324d
         | 8 => 0x1f77d494f617942612b289e97e7ad12ac420c3422ef
         | 9 => 0x23ceb245bde6c46e41e0a526459e73e528434b8e8
         | 10 => 0x28046e15ed93b597b35dc9a8c4cf193168ced6e
         | 11 => 0x2c093a1b604924596a667a4823824a96a49a1
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x8c0b5964638107c0cc611981c610586cae06fdd8fe646485eb1c
        | 3 => 0xbb325ca09003c40351687cb75c839a49194d33c3e9348152605
        | 4 => 0x5c56ab7c5a94767ce4ccff2f1fcb7c65414ce42058bbbf6a89
        | 5 => 0x18fe891d6ebc9e7101c9e24e6cfde0ffad1d3eb936ab68027
        | 6 => 0x48a4659776d44740f22f75aa72d132efd93d3577207b7b9
        | 7 => 0x9f1cac99cd6386489e436a324c4f2ddb76d0bb8eca9d4
        | 8 => 0x120bf17c7c7520c8fbb4e053bcb3de935e3968156249
        | 9 => 0x1cac4bbfd147b28e2f14d1e981314a121e44bffb32
        | 10 => 0x294535c98e13e3fb4696b744058c3c0dc7d27257
        | 11 => 0x370f802796c0febfe56fbf33e279534d6aa044
        | 12 => 0x4534858a454d8a22c1c4da7f9a2df4278be3
        | 13 => 0x52ee471773a18b17df1f00ed0903cee0a9
        | 14 => 0x5f9a5bff9298982777a1bb0042a622ae
        | 15 => 0x6ac18fce7b6ff061a17b93c30456fc
        | 16 => 0x7417a5f01b6b35af06f6989ed814
        | 17 => 0x7b768a8b299c5cf2b445149113
        | 18 => 0x80d76abc26e613a50371f835
        | 19 => 0x844b546b27609e3b0641ca
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x1bab957f8a8d6b5c6a4880fda7c2d1744836f183036555d190f619940
        | 1 => 0x26e5cca9c48c76bd468d7567aa86d940af279d52bff0c87c621eebc5
        | 2 => 0xe19f457cb6584e70ab0fac03c9e14b5a9271b172842b1e70a6fcfd
        | 3 => 0x2e22a64f64d17062c7c1da414a761652bb5eb5844e458d395d275
        | 4 => 0x7092c9970048e23bc47fcc56b3a23dc92afffb9cb4566bdac21
        | 5 => 0xe1e77cf51385537c42e594e9f8db157f0904ff8e7754cdf8a
        | 6 => 0x186dfc75b8ba3651f1af19dfc0955efa9729f2ccb892eddb
        | 7 => 0x25ccabdc81156b335a20d79d64c28a1268eab2e02f985b
        | 8 => 0x35aa851a30442c529efd35ac886f04c2bd607e50a364
        | 9 => 0x47323acdae51b18b38116f3873845b50b3652373fc
        | 10 => 0x597056ee8112822be685f2422d8f750ccede1a86
        | 11 => 0x6b76af9e56067203d06519553629a63fdd4868
        | 12 => 0x7c7583cd3b93412be6668506b89c18265e06
        | 13 => 0x8bc9214a8c9b846452562a30b5ab93f388
        | 14 => 0x98fe1da81d3b5b69057d5d333f1bc1cd
        | 15 => 0xa3cf1f88e0b35ff76c4657969d6014
        | 16 => 0xac1ef71270110d6aea2122883bb5
        | 17 => 0xb1f117881b12d87f3c0a1c8d8a
        | 18 => 0xb561d162c8b7347bee9b82ed
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x792a9f7d96a5a2d8d94ddb89ade3360fb87cef82f7a897ec5741362f64
        | 1 => 0x1e9ed25cb8de3499214b38088797cdca6bdf6dcf8699b94570be60e0a
        | 2 => 0x53bf678fc9b87b987c62b2c2a895d33ae85e4ee20794ab25daf1bf8
        | 3 => 0xb4026a3fcd33a269708383791c5d6493413b8f69d76a7ea622236
        | 4 => 0x14b4074320cbfc19d33ce881cd9d81f7e65aaa1729b082717bf9
        | 5 => 0x21f1e12e49f0187def2aed30258d8621143fa3395461bb9c6a
        | 6 => 0x32cd854bde896c55889521f874ac75ea93f30b907173897d
        | 7 => 0x46aaf4a676a016f8387e1ed504e7e906127a8651ad2130
        | 8 => 0x5c9d453d2c8439f66bfbbde5d94eb3f39d7db6f4ace3
        | 9 => 0x738cf5b4a2924aa596ea5db14f896777a874bdccdb
        | 10 => 0x8a5ebe76316533a15f37f222a73239cc4743df18
        | 11 => 0xa0129456dca8c8da4252303f96f2e7cd194ffb
        | 12 => 0xb3d720dd71e4a2c026fbedb0adc60c293967
        | 13 => 0xc5123ac95fd2383a63abe2a443825d8689
        | 14 => 0xd361017c743bffa100b3bc69b94f2920
        | 15 => 0xde92a04b0d36e94dd0562b11b83d64
        | 16 => 0xe6a048386be72f15a5a759e2f7c8
        | 17 => 0xeba4385bfb5236cba97fded5e4
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x280e27fdc93372c67be51d1002153d870997a258284aa7b09220cbaed13
        | 1 => 0x6a2df4ea7da13cad64a1a8776b64bc9cfab7722ce633911e6453cbcfe
        | 2 => 0xdf19f25e903fb8189c1f887d59d0bb70af8feb26acb5ef6d7a69040
        | 3 => 0x19385062eafe68f811f0b8ff1ad4533885c614aaa656443e36e459
        | 4 => 0x28fabe2f8df4172cf3118986b974017d349457b8d454dce57f12
        | 5 => 0x3d2fdb1ef828cc30ebbd32f8201a681efe72deefbcc4bbeab0
        | 6 => 0x554260931fee50a0d3815b517614b3f265c28ff385c1f34b
        | 7 => 0x70340d35f5fd90911c26f4cdafa3696d7fc5716160a1f9
        | 8 => 0x8cc5f33ac328767425572175b24c27577bdd4d43f6d7
        | 9 => 0xa9a398351b28e18915b8e435e7647465afae2c62ce
        | 10 => 0xc589d977f8f42546d7b9db438c4b0a620ef2c8e6
        | 11 => 0xdf633bc3e7034669ae70c0e50f122cc6fae18a
        | 12 => 0xf657b990269626e6a326afcec743754ea2c8
        | 13 => 0x109d1a10946c9951c951d9e038e7190b68a
        | 14 => 0x1197a8e4bf0d0fde6fc9d21fbbf116bf8
        | 15 => 0x125339debf682141aa91793a389e446
        | 16 => 0x12d0b5bc4b4864ca6e951a3ff9720
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x727e721601898cbb4baebacbd14109456f772499fb4348d7594e3df49c5
        | 1 => 0xf729a7918a4fc0589fea740d8da75880237872f56a5638d3f1d0c6741
        | 2 => 0x1c52c4e90c7765737f956ac8f0223381e188bbbc98990d968b7ddb6a
        | 3 => 0x2e76e54d4ee53dca5c0b937fa19dc20ff08b668bdca364c51154bf
        | 4 => 0x4616bcf7340a526f5c2efd87dfb4731f455c3e2b973f874915e2
        | 5 => 0x62bedc579678474ec65e0e01ff5c10bf158643d726628e6d51
        | 6 => 0x836b3319625c8d574c71598751e13ad23075817aa1850a24
        | 7 => 0xa6b663308c037b6e22545ec2f8666fbbb00983c40d8acb
        | 8 => 0xcb0b05173f4fbe8cf2143a385770c6ee33fafeec636f
        | 9 => 0xeed3538c0c2b9ab71115a1732dbb1612cc85bf448f
        | 10 => 0x110a070a3ac7630a6d889c6e73d8325f15b9c4ee7
        | 11 => 0x12f448b5270857998536e65428359111f946979
        | 12 => 0x149df703692c7833e457c6fdbddd7dd340c5e
        | 13 => 0x15fdff96947f58c3b18e38ad30ba8d49b84
        | 14 => 0x170fdd71b7091f30db75f8452f5e4a752
        | 15 => 0x17d2ef778f1343edc584c549d71cb91
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xfe244040b1d7b6e25159a4db3c2e7d9e66fb03c316fcbc7040c8dc5bf53
        | 1 => 0x1e37ab2ba9a3bcc52131c38563ce04900860233eda3becaaa8840ed139
        | 2 => 0x32b7f282ce02eca8bfb91ae382d3548dcbfbc5b1959c70fb0382410d
        | 3 => 0x4ddce36fd78aa61cb93573752fa7dac4579dc3ddc192829f40cd9f
        | 4 => 0x6f7b044cbe31343d478e2cadc8349c77ffea9974dfee0414c41e
        | 5 => 0x96a3278567ae07340536a0a455db36d75e6d4782c0c40b19a7
        | 6 => 0xc1d3350c409f7402dc6d13eb4e64522192d60bcfa84fc4d5
        | 7 => 0xef3246cf3385613f725547383951dea6d882739fd4605a
        | 8 => 0x11ccafff6441fe116f13e2d4d9b97848572e395591ea1
        | 9 => 0x148bf9f80039d4071d52ca965c7b4239c390f5b2b84
        | 10 => 0x171719365bdb3f39acd8b512b25ef14baf2804235
        | 11 => 0x195995e1628d4284545c01c2323948d6044571c
        | 12 => 0x1b44fb44912a76ecbabc2f50365a145a76a62
        | 13 => 0x1cd0b257f599202522f10f18e04dbf792d6
        | 14 => 0x1df9642417f9ab265520c5452115cf654
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1ed6305eb7252547bcba060e75ae598ea1b5980f0e0d7eb20c4bd4f7a1df
        | 1 => 0x35b122647ecae1a370bde993076d2d0c5a35156f238059fab375e9921a
        | 2 => 0x54817c0548cfd25afa38889dcda6583cd94d1b85df517c45cfda9687
        | 3 => 0x7b6f056d793dbd69eed4eaeb58d78664208feae904f60b00cc3bc2
        | 4 => 0xa9cd413fd405a9ea26ed8a8f833058d814833228ac60f4a66e5c
        | 5 => 0xde17e114c6fda6e7054bc4ec150014ab69e241aa81512b0d10
        | 6 => 0x116391617e01d319543f44ab13d4af3904aecf3b0f3c2f67e
        | 7 => 0x14fd38b2872685d49a87ac6de664a50c83b6486f8798819
        | 8 => 0x18885f891c3a8d4b2fffb1d1600edfa78bef58f015c2c
        | 9 => 0x1be234e7071b1a68a5b5246ab31d7b23ea737355957
        | 10 => 0x1eeda256cfdfe6e9eb02047763163f112fb0fb891
        | 11 => 0x21949dcf8ce0850cb5acac492f8ba481fcbe1a5
        | 12 => 0x23c87a7f8369cf1c4ee6f2b147ffdb34c97f8
        | 13 => 0x25817c174231bdd6f6db1ee960d4caf3287
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x371af0ecdfe96529b1e42cdfc0ce83ad89cd697bb75acc0d358ea8cc9f9f
        | 1 => 0x59bde723bcd9fcea48b9a15112c3c8847a1f169b500ddab4a5c0cc7161
        | 2 => 0x8659bd3e39c95ab6ab8345faf5d929c31f75a20713a820a881765304
        | 3 => 0xbc9edb19e7c836e8f05cda1b58f2b960633234db3dc0172ea08ce3
        | 4 => 0xfb3a3623b516faff15667499a0d42b47f922d0290a80e633c1ec
        | 5 => 0x13ff19fc6f77e38d84106eb86e0cec4fc34b665821024dc76ea
        | 6 => 0x18800898cbb0650fd0f68e6bd7a8d7fb2bc03579a6de3aeaf
        | 7 => 0x1d070fcea98b9a4b1b3118d36a1ce738c6fd01d4de0e6f5
        | 8 => 0x216686db4ff1de06d4b79db1df93fa43c610bee931721
        | 9 => 0x2576366cc6e8a9839c24faf93a5042c1444abf1d17f
        | 10 => 0x2915c07f6646acbd943c039efe2c180d135842a53
        | 11 => 0x2c2db710ee9411982858e34843d70a8bc912caf
        | 12 => 0x2eaf9c680ab2a9edf4b65ec3312990161e114
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5d0f6202effc91deebd41e3e941ef5b657a879db9d8f6c43bf4d7fa9fc79
        | 1 => 0x8fbc654085f73c819f8f10f84100f6e36c26deddde6b6cf70258abf177
        | 2 => 0xce9d507514e37a606d3d9dc3f834f40567c953ec35f31120c20ab8af
        | 3 => 0x118bb766deceb261ae7075bc5cb2e2a5bdca28d5f4e8602986cfb84
        | 4 => 0x16beedad924f6878cda9e4f57b7a6a3893370f1e3f7eea56e2b97
        | 5 => 0x1c51f671debb1406b705d618602b3515c0ad3255caa0c311913
        | 6 => 0x220b9e70ee5b4e65dac0cc97b03a52ed8dfcd3f5c50fcfb6c
        | 7 => 0x27b18f8f64ee5a6b309a0c5bd2ee6e00a6454844c141e41
        | 8 => 0x2d0dad789cc463615ffb9fc1d2dae2e9bcfd37b374523
        | 9 => 0x31f1f96609c88822ec386638bcb4da4d0b5121e88a0
        | 10 => 0x363ad7394a24e8a5e5d80c7b3014f90872fa893a8
        | 11 => 0x39cfd3e89c8e4bd75e8dca2b4c60fcb132098e9
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf19_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad19_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf19_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf19_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf19_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf19_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf19_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf19_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf19_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf19_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf19_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf19_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf19_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf19_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf19_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf19_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf19_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf19_32 8 15 16
def radBank19_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad19_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank19_32.get ((j * 9 + k) * 32 + m) else 0
def quota19_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,1198750,770305887), (1,80962331035,2211034664319), (2,10816854710047,19118946803229), (3,7821,19747)]
 | 1 => [(0,1198750,770305887), (1,80962331035,2211034664319), (2,10816854710047,19118946803229), (3,7821,19747)]
 | 2 => [(0,1198750,770305887), (1,80962331035,2211034664319), (2,10816854710047,19118946803229), (3,7821,19747)]
 | 3 => [(0,1198750,770305887), (1,80962331035,2211034664319), (2,10816854710047,19118946803229), (3,7821,19747)]
 | 4 => [(0,1198750,770305887), (1,905113628381,3890301497979), (2,525729491032,686523793761)]
 | 5 => [(0,1198750,770305887), (1,905113628381,3890301497979), (2,525729491032,686523793761)]
 | 6 => [(0,106576750,14464632767), (1,450776208682349,657460953158451), (2,174328208,567844329)]
 | 7 => [(0,106576750,14464632767), (1,450776208682349,657460953158451), (2,174328208,567844329)]
 | 8 => [(0,566805667640,8635385761899), (1,346947615237978,400106206967987), (2,869,12927)]
 | 9 => [(0,566805667640,8635385761899), (1,346947615237978,400106206967987), (2,869,12927)]
 | 10 => [(0,43201996908662,152115641498067), (1,108913644589405,152115641498067)]
 | 11 => [(0,43201996908662,152115641498067), (1,108913644589405,152115641498067)]
 | 12 => [(0,230991866608198,432944518109883), (1,201952651501685,432944518109883)]
 | 13 => [(0,230991866608198,432944518109883), (1,201952651501685,432944518109883)]
 | 14 => [(0,117813704958,163754883383), (1,45941178425,163754883383)]
 | 15 => [(0,117813704958,163754883383), (1,45941178425,163754883383)]
 | 16 => [(0,1526914,1774409), (1,247495,1774409)]
 | 17 => [(0,1526914,1774409), (1,247495,1774409)]
 | 18 => [(0,274,289), (1,15,289)]
 | 19 => [(0,274,289), (1,15,289)]
 | _ => [(0, 1, 1)]
def scalar0_19_32 : ℕ → ℕ
 | 9 => 0x417776dafed215d1c5dd5ed944595e6a332ff
 | 10 => 0x6a647d6219bad8bee3308e4e36652640aa625
 | 11 => 0xa7fae7445db74b57eb4a95b5726a4775922e2
 | 12 => 0x1031534c48b23da93b7107fd49beca70b3e652
 | 13 => 0x187ee49783bc857faef356bd30ef228fcabaf1
 | 14 => 0x24751257a51f2dd581186875cc786c830d00e5
 | 15 => 0x3582d088c76e9828ef5820bd226f48c2fcb45a
 | 16 => 0x4d9adb4f1428c108574d754ac32fc2dd0c3b5c
 | 17 => 0x6f601342abb1da6cdcaf37cfb8a6e2973d0c41
 | 18 => 0x9e6010905a0828ee9c136fd6d90914fa002037
 | 19 => 0xdf604f505f8ca619fd9389fb390ad0c5e9359d
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_19_32 : PairBank := eval%
 buildGuardBank 19 9 stateBankCell gBankQ19 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_19_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_19_32 : PairBank := eval%
 buildStepBankFast 19 32 9 15 rad19_32 quota19_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_19_32
def bankAt19_32 : ℕ → PairBank
 | 0 => bank0_19_32 | 1 => bank1_19_32 | 2 => bank2_19_32 | 3 => bank3_19_32
 | 4 => bank4_19_32 | 5 => bank5_19_32 | 6 => bank6_19_32 | 7 => bank7_19_32
 | 8 => bank8_19_32 | 9 => bank9_19_32 | 10 => bank10_19_32 | _ => bank11_19_32
noncomputable section
def V19_32 : ChainDetailed.Page := pageOf 19 9 bankAt19_32
def Oe19_32 : ExactOffers := exactOffersOf 19 32 rad19_32 quota19_32 sharedEBank
def O19_32 : Offers := offersOf 19 32 rad19_32 quota19_32 sharedEBank
def G19_32 : Mix.State → ℕ → ℚ := guardOf 19 gBankQ19
def L19_32 : Fin 19 → ℕ → ℚ := LRootGe9 (Event.width (1 : Fin 3)) 19 V19_32 scalar0_19_32
end
end Uniform2754.ChainDetailed.Product.Cell19_32

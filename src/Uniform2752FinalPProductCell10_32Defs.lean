import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ10Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell10_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ10
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad10_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x4f1d4e3c8854b74e6738e08fe72b5191
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1ce5d0c3ab0dea7d2aa6d8e6c6953a1af3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xcf3fa6837f3389e656c7d7ef1480ba6e39
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2b8f2c5c2707985ee333a40b3bcb80c4ed6
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6bbdde1f2644d4b4400f3dd5b28f2b4b628
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xe2d62fceaacdde713edd0df0038e8a3aec1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1b0937cc8fee050cceb546d119fab07daa5a
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x303409ddc201a863e4237c33f841400bbbc9
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x11ebbff2fb8c555b642238bab37a4617097
         | 1 => 0x1139b778bbe32823f09d8b08cbe83fc783
         | 2 => 0x4a3d6a5e4ec6961110be3c8b76683977
         | 3 => 0x99ab1a937d0c065fb1ec90ec581f10
         | 4 => 0xdf1fe0ab0416d6d41339acb86595
         | 5 => 0xf34761fa9d87c061819a6557ef
         | 6 => 0xd9201e32f2f22dac2c21e1b2
         | 7 => 0xa9345a9abd4217c1d2698e
         | 8 => 0x7802be12d6713e776288
         | 9 => 0x4f8cdfbf8b0ae9a3d3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x7b843b32cac9585362429f88c7680b9db78f
         | 1 => 0x19351787995b24562ef8b686f9410d172bf
         | 2 => 0x2dfbefd3f4e4db5f83255ccaa5e947f58
         | 3 => 0x3e9ba6c54fa8bd66aeda076c14731da
         | 4 => 0x46432be712ded107d93e57464cc36
         | 5 => 0x422b8ad6ff0428acda23eccc8b8
         | 6 => 0x362d9f9a056ae4267c962df78
         | 7 => 0x27fed5a78897c052417ce80
         | 8 => 0x1b5cfdaa6f3a47cef14cb
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x30ea9cb095c40969819d99c400bb4b65f9e4b
         | 1 => 0x64f248bb0181a186c29fa06925ccfa96098
         | 2 => 0x8ed45832d0c44c7450f2208782a0c6af4
         | 3 => 0xa308b1ab08095cd503effa9dca2529f
         | 4 => 0x9fe01b28d007562ddb3b6f9ae5a35
         | 5 => 0x896687779bbc9b649f377fd6d81
         | 6 => 0x69f6e668b8786391fa9800e84
         | 7 => 0x4b293cf692acc3c174fc1e8
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x9d0c6fc61202de80aefd9ef88771b751a8f27
         | 1 => 0xfe2f19c5d246c0ca12ca668cd656352fba5
         | 2 => 0x13726b0eb07a944421706c3f61af67095f
         | 3 => 0x13fbeafa9001fe76ac306b40b05e15aa
         | 4 => 0x1209f09a85c12e29edbe47103a8ee5
         | 5 => 0xe980499b19e82f02108a3aedc4a
         | 6 => 0xac9e11aa3edc6f83c02109af9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x17bb428139c238261f5a89b00eb2009fea3d5b
         | 1 => 0x20caf4137f03bff62005b4e469a3d4ae4e50
         | 2 => 0x24466b8b2f2969e60860b5be0404ef1de1
         | 3 => 0x2292c2f57cf322bc6c2274fae5ff331b
         | 4 => 0x1d669ef267c156507c463538602718
         | 5 => 0x16bd24c09ad3bbbbebbe8dfab720
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x314f1b7477ee57a740b849f7118d67a17c0bd7
         | 1 => 0x3cb5f2e6aadd25e9afe824be8009e7ec59d0
         | 2 => 0x3e1ed3ae786eae07a4184e31a4f2b530e4
         | 3 => 0x37d114fc94914e0690f4ae2d8a2caa41
         | 4 => 0x2d4d4c62034df1428efb122c3a232f
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x5d3e2a16344346bacd0e9f42c48d8f6bdaa32e
         | 1 => 0x68eae5d6b50cd00b980d543df34858f9bf8d
         | 2 => 0x64c671f13b33b7176aa67df7a40efbae8b
         | 3 => 0x5644b43bb1ea2dd9f19499cf1e19d47b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xa54bfb27d9653c14c1aca24c63ba670e572822
         | 1 => 0xacdacb7838ca6a37dc2a91190dde93183c44
         | 2 => 0x9d779ab45e58d2fa59d7c26ef41b15558c
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1398420230c0a4243bc96fc0b480cf008
         | 3 => 0x28f39071e3d50597081363b6f3280afb
         | 4 => 0x19471e0503876eb038361f22f908857
         | 5 => 0x823365daddf65655dd3a7de8c3315
         | 6 => 0x1b3e76ee19a9d9a96f6a4f3e5a69
         | 7 => 0x42bef37a67a48eea98d2671589
         | 8 => 0x83e65de25f39e54c5c15db94
         | 9 => 0xe0550bd2a1df5ffa2e1c2c
         | 10 => 0x1567d5532ec25dd443368
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1b58785799163bada5feb71b4d6fcc25cb48e
         | 1 => 0x743fb7eabd2f5ad8191208b5ace2bcf25446
         | 2 => 0x3acd2711211094b3ccb698255f27aa54c54
         | 3 => 0xe7b315e6522f0ddec64c5ffbfcbd30908
         | 4 => 0x2866d39abcd78e72b2088fc223dbb0b2
         | 5 => 0x5a0a92beae58e550ca4704962158fa
         | 6 => 0xa9aac32ebcc415660bb0d62ded0d
         | 7 => 0x1199b4f5ec414ef93bc39a77171
         | 8 => 0x1a87ebf7aead1e22bd2afff1e
         | 9 => 0x2525b8d9110d9b7e65fbf24
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x178f933fed61f8a33cf627fa814578de0fb19d4
         | 1 => 0x7f5c589478f12bcc4d1e4bec9e4954ca618d3
         | 2 => 0x1a204d55ab16523a0def287c7de45984b233
         | 3 => 0x403e0f30b661f6f98b701b6a7577649efb
         | 4 => 0x8303c886c2818e147eefb56b6638371c
         | 5 => 0xe931393a86e72f875ef8da76a72849
         | 6 => 0x175b17ec6f0cd1508492673b730c6
         | 7 => 0x22765a07b3d836da1901065792b
         | 8 => 0x2fa0fd9f8893c63ce611edbec
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x9ece024fbed40f9b22e30ee21a5b110c8c145b9
         | 1 => 0x1ff0bbee5bdb8eec4580ae6a4834da96624ac2
         | 2 => 0x4d34a2cdbec0e4105cd78d6a7d1c41925c8a
         | 3 => 0x9b8505296c276f94c6ac9de5be5530ec99
         | 4 => 0x113256d83a80bcda72d085a71632c62ce
         | 5 => 0x1b8a2c169fa75b6ba52a26ff2d55a0f
         | 6 => 0x28c01c81d4129d7891d5e0b2978a2
         | 7 => 0x3895410f0929cd37596ae1196b5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x208c32bda7580b9dae9e1e10c87b1648936bc7c9
         | 1 => 0x51be18546b79d179c8f9f4daca1891173bc87d
         | 2 => 0xa84e75f1cf487ba9bc1e12ac3d766395dda7
         | 3 => 0x12e90d2c9ca51c788c522dab353d6efe039
         | 4 => 0x1eb87fae5d7932f7692c050e9857edca2
         | 5 => 0x2e13c8ce1886ab7d88dc30c4cc2ee1b
         | 6 => 0x40cc0e3014e82b92c44bb827f64bc
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x4f879ef9ed40c766e8d156cb2b888054028e84db
         | 1 => 0xab9ab4f9d3d3fcf110be8a9e5feb1495a39589
         | 2 => 0x13e39e8cb40dcf86bff917118ce7c25a2227a
         | 3 => 0x211640e22e730dd461582d9218778f60f3b
         | 4 => 0x32a1bcf8d03dbcd97d5cbd64470cdf39d
         | 5 => 0x4876ba4bd0e0d1baa25f6dc204ec09c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xa64f38de1f8ff2d49f48e6afdfa2c86327c0ad1c
         | 1 => 0x142bde6a8208ff2894c252126d8e2fa3f10af7c
         | 2 => 0x22a845e375136da64def3f0d5bb846c250596
         | 3 => 0x366642ed449b68e4ccb2c981fb7589f5032
         | 4 => 0x4f88d55c2649194dbff0749a948890260
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x13bdb7fe1c737bcc7b754ee671dc1b8cb372f8bb4
         | 1 => 0x235d8c666111e3a8e80087d77aea04955c741af
         | 2 => 0x3943047ef040eef1eba449edb67dfd421a7bf
         | 3 => 0x55d5b28f586143b2a7f5bc1f95c45d82b45
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x231b4d9d229d7e14a80d720c770767fa74772e374
         | 1 => 0x3b09956089aca32588931f9627db3ce45b2f9bb
         | 2 => 0x5b1b6a7d8f9645282096037ab412f164978a7
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x43d8c6c8a56eac4f8f3e60716b12d76765d
         | 3 => 0x8dab1e650dd70a4f63027f7ceed9dd5146
         | 4 => 0x576e6ce5fea3bf3a761b3efe8e679b82e
         | 5 => 0x1c25a862d835cfe01ce19774e16f1a56
         | 6 => 0x5e3e0d92515c4076259fa5f8dcb7e3
         | 7 => 0xe6e99e506dcde0feda29193fad02
         | 8 => 0x1c85e2294f0f7e8642f984a005f
         | 9 => 0x30841f00f39776e8cdac8979f
         | 10 => 0x4a13982728f59a5261a2b00
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x5eafca38382296610984b5f2b34910a421cf16f
         | 1 => 0x1923e36e80c13fd07f6fdae6b7aadaec70900c0
         | 2 => 0xcb62988f7a9d533af6c00a997d6299b9df7b0
         | 3 => 0x3216b0b19481cc706b12c526cad7ceb987c7
         | 4 => 0x8bc11268faf878dce295a910d89d18a67e
         | 5 => 0x1377db4f49c36548364fc55bf1016888e
         | 6 => 0x24b0166a8de12bca32d1d7eb702dabd
         | 7 => 0x3ce60f24bbe6d525abd8ab7f6ad38
         | 8 => 0x5bce9086e3e1f575476b85186c5
         | 9 => 0x808dcbb6670173a3c8460f4a4
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x518525e3af5de0ae1542bad9fe55c0f487eeb9c63
         | 1 => 0x1b886e9138536edd6396c0e0d8161ee75843acfc
         | 2 => 0x5a5de52ffcd649493ed8050fcae8e562e8b8f9
         | 3 => 0xde389f71db9bae29cf2c6b0dc03fde4e20bf
         | 4 => 0x1c53bacb8f3614cf47d238ea354fae8e38c
         | 5 => 0x326c73efcf23b40567067fb15f3e07f62
         | 6 => 0x50cfc0beee1e8433524feed50a8202e
         | 7 => 0x77400280ba03b2c6bba037a80797a
         | 8 => 0xa4d2ba79d77de885289f3644639
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x22551a095e7544b7a3b654ef575618968545d7495e
         | 1 => 0x6e7a1fe205766349e3c99680d56300be3b43aa72
         | 2 => 0x10b0e91742beaec69e24295d57f1ccb84bfa6fd
         | 3 => 0x219fdf8e8968a2cdc67260dca7e60d1c1d3b9
         | 4 => 0x3b7e6ce1539415e161131c09b728650260c
         | 5 => 0x5f4903643498ee9cbe32bd0972d41740c
         | 6 => 0x8d0135d848ab3c2b6b262088ec0a00c
         | 7 => 0xc3cdcb12e1d832bf2f2845886dcc1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x70947555c29afe6b0b356633691c4e526fd4e8217f
         | 1 => 0x11abebc457e9784b965203656cfe224094f4c0022
         | 2 => 0x2463552a489aad8a5ff190e6196e298e8ae6597
         | 3 => 0x416ba6bcd367a3d1bc8a03ad2c6e1760e53ae
         | 4 => 0x6a4999b6ce6d360458110f52f49057f49db
         | 5 => 0x9f6e6b30c9074821242ea409dbbeaa216
         | 6 => 0xe03891180f33f5af68a1279fdf7665f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x113171d8ba0f0a026218bc2ec71b53e8cfaf3481866
         | 1 => 0x2519972aae890133a4fd1c316f36bc713e6f4d79c
         | 2 => 0x44cddebc2345b63a929c93643176b21d3f3d1fe
         | 3 => 0x7278528a5f78e4daccef1bd83c71034849168
         | 4 => 0xaf2f18070bde668cb703e4760b5782faccb
         | 5 => 0xfabdd59d687634871811f1ea7844a7e91
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x23f462a125cf7d1694ed1465bd1693bdbdff2c82be6
         | 1 => 0x45c73621d716f0f84e905e4601aeaf0a81f920586
         | 2 => 0x77e606788efcdf02df77df6bde570e36037a0cd
         | 3 => 0xbc367c222c2aa4ae10c50826ec8740437fc35
         | 4 => 0x113329dec935a6b0a878382134bd910046ea
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x4449baa8609a004b2c2793c93594d2c890fc2c14af6
         | 1 => 0x7a58061fba3ab29869f9199cff0a1cf65d0e1d6c9
         | 2 => 0xc61bbec36f56f91d2a1ece9cc1f6b67079ff89e
         | 3 => 0x128fc672392b46a231b9971c21c717f15be1a6
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7971e8b97bce1ba3af6dfa27b142ce770c00b4ae7cd
         | 1 => 0xcc3e72642e293a2911e6ea31a857c568e91da2d49
         | 2 => 0x13b3747a1bbce94f62d40dfeb2d5bb2c9c27167b
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xeb18f34777a0ae5aeb705f707fefb07edd318
         | 3 => 0x1eadea0a625bf4711a75fbcf122edce3a2a94
         | 4 => 0x12ef069cc50290904b4bbc8ad692a7b20116
         | 5 => 0x6186cc16503b41efcf27294dd1cfb084f8
         | 6 => 0x1468a91f59bdc4034ff0767c64a6615f1
         | 7 => 0x32018e520f9904c47399d0f5ea2ef81
         | 8 => 0x62d4c14066832b3f17fd4b330c4ae
         | 9 => 0xa81b90b546706e80c0d6629579d
         | 10 => 0x100ad099529f27a1099d7738ee
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1481a031069edd230a726956b6473a6d4729cebace
         | 1 => 0x571c28708ee5b172331e22a219f8ce34270f760a9
         | 2 => 0x2c0b494a6ed990c18c19bf8b138b7bbffcfc9e1a
         | 3 => 0xad8d2399fda67fb4ba0dbc75ecc67856f756ab
         | 4 => 0x1e43c14929b5060d871f3bce6629e6a17a3aa
         | 5 => 0x4374b05f7097dc6f7f3a03e4424ac18603b
         | 6 => 0x7f1f18ad96b35e0d8dc0fc5dd259c2ba1
         | 7 => 0xd3031a0cb1705d0f5a90bda20d7bf4f
         | 8 => 0x13e1c34783649b47b1ee91165d8056
         | 9 => 0x1bd70d5ac80f2457af367303d166
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x11a76ae18399437886d7dfbe59247ae7e6fb1d2f6080
         | 1 => 0x5f6600370aa767a12c28c1a4a0eedc43c88808fc4a
         | 2 => 0x1391c41ec8656904ea90097622e404b3941217ec8
         | 3 => 0x301f97d6f6bc57fe374a3bc5686fab992ff5e9a
         | 4 => 0x6226b02df39ebbe0058d81131c69282ada264
         | 5 => 0xaeb715f913b4673fb57cb37e3a187ff8981
         | 6 => 0x1180261ca5ac98cdfedffc74863b53ca23
         | 7 => 0x19d332c1fe8ff2ee109d888d2bd66605
         | 8 => 0x23b1d03489e9042edbf661ea8b28b5
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x76f554b849b4881b9af7794c008e7f7b7b2830d04a1f
         | 1 => 0x17eca407091e27873676501e2538122b5b14bcd1f6d
         | 2 => 0x39d5319c2ef43b793e1dd1e8af052e86572ebc7a8
         | 3 => 0x748191d49f8adc477abe381c52201bb5c457c89
         | 4 => 0xce247e704f2298880e8ecd25f0008f5c59c59
         | 5 => 0x14a28d13b1f56a11a37b85ab91705ad0923d
         | 6 => 0x1e8941f883e3908348e3f9e9a6173f85ae
         | 7 => 0x2a675d794be958f40e6dcd86e230e9b3
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x18613a48089d3ddce19a5e99bd1a7e280145aa12606dc
         | 1 => 0x3d3ae59d8436826c61086be8b873dfaf9061043af84
         | 2 => 0x7e14c9918ce0f41e8227e1375a7a7139ed8c7d3cc
         | 3 => 0xe2ad73e31c3008d5285063567819867ba3b3e20
         | 4 => 0x17047f4292594333762050d4bade7d74b60e08
         | 5 => 0x2286cd1a720a0fbed063af22f3e01039d2ea
         | 6 => 0x308ec7599fa8c7ad70669c0b3aff1c8f9b
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3b92864b9f93b7982f3a8b09cccff2fb6f3d4eb85128e
         | 1 => 0x808c39ea067be241296ed311be0ea56ad4d4ea4eeed
         | 2 => 0xee66af9fbd2cafa1fb7ad9cdcf60895d9e4593338
         | 3 => 0x18ca1cce9549d562cf2f0d54ab13374aa5fc44bd
         | 4 => 0x25f01868871f484e879d51b976e6fda5bcd3ab
         | 5 => 0x364d0a727bb8ad8ea5f0e40406fa5a2b47e3
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x7c9441c863b384f9943cd86e9b0bb93e43a52b0b69f51
         | 1 => 0xf1c67c2ce418acca28497c39183de0f6eb4639f5253
         | 2 => 0x19f70c16de01d5c499a81d86679ed794131c22978f
         | 3 => 0x28c26155d4194a34f91a65042cbfde15a85b92d5
         | 4 => 0x3b98d83975c28b52f5fd97ad6ea6e2604c3342
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xec9c918084ee319d085dab59deaf7d1b904046dd2fca4
         | 1 => 0x1a7e98486f46b0f0deb9bf2c55b6b74e66ade872e2ff
         | 2 => 0x2ae6f3b39083cd7667d5da7a938a9d7218cab4fe4b
         | 3 => 0x4050bae9115402ae928a00cdb6b397b73f6f23b0
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1a4cbf30884e89cacd44ece8b29ccb1cc942d9ae6acb5d
         | 1 => 0x2c3b123c514ea82d955cc69ecded26bd96109652d080
         | 2 => 0x4443579978087d0652492d7f400e3b37db8e00ee26
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x32ead5b02b033f65a4517a501c7fdd37d5e1feb7
         | 3 => 0x6a501177dcc16701af79a32d30a0ee113a693a9
         | 4 => 0x419c64ae5e6e12d317dea76eb3b548ef6b3780
         | 5 => 0x151f59abfbdc6174a9e699ea26733137360df
         | 6 => 0x46b90bb14b4974fac1f29941b7512c8eb41
         | 7 => 0xad49265cd7355fbbd48b4333b5a647aac
         | 8 => 0x15679f3d88a8a6da8d59b3052db31c9a
         | 9 => 0x2468876845c4ba856d2f64fe4b4869
         | 10 => 0x3796ed74cb36c880241e84828896
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x470f5f1916266eb1eedabea918e5cbc1aa1392349bbd
         | 1 => 0x12ddc612ebeb61a0aea11f08b02d11ed8165addfda4d
         | 2 => 0x98a033a521ff7e0380903c7da19dc35ca000abc33a
         | 3 => 0x259688afea79bdb499cad86865126a2954645a27a
         | 4 => 0x68e05800da9577338d025a6dfc5f1290840b95b
         | 5 => 0xe9c128932dd539d8c6ac2fcba891e8eb6d7c5
         | 6 => 0x1b883032c3df11c3e51ab230d94372a6eaf8
         | 7 => 0x2db36231ae2acdc4cdec440888f5ccbf7b
         | 8 => 0x44e52f7f3e184f076b271d8f88f90da9
         | 9 => 0x6078988292571b9c99eda05c756a12
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3d2d11a9439a8a48c29f051b9586263bd32f8a9826491b
         | 1 => 0x14a95763ac316fd4a48f7402da118f1df53796ee244a7
         | 2 => 0x43d05e1cc3b6e5b69e4342f3efde65e9f924ce3f17d
         | 3 => 0xa6c329bd412dc67ec310ad30464c5cd9de2dae6ae
         | 4 => 0x1541f7b9783e7aa2a7b3031c76ec9ade963b6cf7
         | 5 => 0x25d700b6946e963958741f69aa545b0afdc0d5
         | 6 => 0x3ca4e39fc09f8d7406615f0bdd6b876aa3d4
         | 7 => 0x597d58fd70ee9a9a0a0d4d9d5dd782e24d
         | 8 => 0x7bb05a2c47cc0335bcaf3101993f752a
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x19c39bd48ed3135e4ef7e9db18910a7aa6592d3a05f63ad
         | 1 => 0x52e7bc7d0c7ca4e2d63ecf82078e8f7193d3e29f68977
         | 2 => 0xc86887314c5b88edf0ec8198726bcbeb3311dc54b63
         | 3 => 0x193ba93e14cebc3f44cd151569c111cb0b8940a94b
         | 4 => 0x2ca57e934745888e1eef30cb8323e871047bfdf1
         | 5 => 0x478175f4dc0bd6b9fee97b5a5c626dc7fb4cbd
         | 6 => 0x69d0b3e4b7b78dc523d73f5c1a9d9f184537
         | 7 => 0x92f0268afa216ebf41e950f53bb98fed1d
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x547bba6d6261d66f9f95ada25e0cf60ae81ec7ce6c99e49
         | 1 => 0xd42e4cd0d7243184a6809b411647fd259a2d681dd98b6
         | 2 => 0x1b4e8d88390fe2955d3ad328098141a152096e392b69
         | 3 => 0x31181128800e4dd0e8bd18a0483245702c0024248d
         | 4 => 0x4fc32224a855c51c5d237969be9ea99dbe20aaf3
         | 5 => 0x77a4b156878b64b44525f17199cdfaeb8175ac
         | 6 => 0xa8437572e2439ad5b555e8dfb5398be5dd4a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xce6fb180733a13a2fc02c3d158864964e40b7c579b6caa5
         | 1 => 0x1bd74ffc693d00a1329c7df2f8fcbe2eba9edaa089ef87
         | 2 => 0x33a21788c46e0af61ef8e44c4085b24143b73d4ae7c4
         | 3 => 0x55e714e62accfc880ac842296336e1fa4047076e91
         | 4 => 0x8376fa047aa8110d40002743fad2469df544d848
         | 5 => 0xbc2a6d8963e6fc004ed61a63e3bafb6914176d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1afb4594867863aa3f25bc2dea489daeaa55220dda702a25
         | 1 => 0x345d2f54d8c034feffed88150b4d0fd52dbebd76fc4b90
         | 2 => 0x59f9f2061f04a73dc128ad37d0582c72335d65f5d4e3
         | 3 => 0x8d3dfaa47e47ba8653cec5e5806088d39460ffa426
         | 4 => 0xce84cb49d7020be52c1c69d10d5742d4a4d9ddfb
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x333ee3480cfd0009531fc5ba493f6125a6cbe5e1620cc972
         | 1 => 0x5bcfb0123e5016668baca3a7880d667f5d15b7481a62c0
         | 2 => 0x94ab03cb826ae79848d4468439dcead764d51061b77d
         | 3 => 0xdede98d528ce626d744192b674a5723b730a4dac19
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x5b22f86551ae9f42bd3bf722078fa223ae6a17deae9a4796
         | 1 => 0x9945b19a6bedbf8a247af2a1fcf11fbea1bf9d7bc5a54f
         | 2 => 0xec8ccb7deeb695e5af1666cb5704530f500fc94a12dd
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xb0696d181f246bc40074878e17b46416773cd8b24a
         | 3 => 0x1706d338d0e578323e2452b7c2b5ccf1db0c682e67
         | 4 => 0xe35d467acf51822377deff492e5ce942a8bb7fc1
         | 5 => 0x492f10f9d11186551ca1986085e3c2621acd431
         | 6 => 0xf4f88f435fb9f16e1f524f440246bd15e825e
         | 7 => 0x2580411d0c4c96312a0b350e9b6adcd82fbd
         | 8 => 0x4a15b672f2208a8d57f500d20242e5bc07
         | 9 => 0x7df507d587b03ec9ee18ea5625328e49
         | 10 => 0xc039c958fc1e9ba41e9fb0cf8ee74d
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xf633fc4d033711c6ecf328bb4a38878376e8b54eacae01
         | 1 => 0x416093c9b5528a0f07dacd52787d4d84343e55cb1e4f62
         | 2 => 0x210ea5bd3f1be0dd1d094e7c7c3925d9767ec80e986b6
         | 3 => 0x823d1a72dd4073f7ef553064d74c30902b731107235
         | 4 => 0x16b4cf0d6d3e8a4d66eeddf3d4d8c862db094c1bbf
         | 5 => 0x32982e6a7898be161c28a832e670a52104314087
         | 6 => 0x5f502e7cf4a6ec3c4618f10561ba2c8e97cdd2
         | 7 => 0x9e26d31f568977393e6dc1061ddff7f0d6d6
         | 8 => 0xee5240aef3f6d7a265333e18ffa2e81d2c
         | 9 => 0x14d919b223848916af81e411676260b77
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xd3ff08e27f6d8a30aa2a3144f7d4e04a63006a1279b416e5
         | 1 => 0x4799c1df0ff6a41d1854edaf8918630192bad17a4782267
         | 2 => 0xeaf839074e8e43afc5ce14a2b742f1aeb7c8cab5e5061
         | 3 => 0x241af7c22d1361ac26ba4ba4fb44db15734313a43b18
         | 4 => 0x499e58e4847336616362f973640e59402dc8202f91
         | 5 => 0x8300c437083b572ea85cec3c9fa49100636ea679
         | 6 => 0xd1e0b0368a2612ab0370110594d1c83ad710bb
         | 7 => 0x135969cd3e38fd658cddbf1099f596f5b7afa
         | 8 => 0x1abba57e87e1ac4190aa0a62f17c84ed3a7
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x59487ce5ec367669baee1576834cad46e4df58c948c22187c
         | 1 => 0x11f450528c508429ca271df43344e507913cb13720934e5c
         | 2 => 0x2b647c8bc322cf24e432827aecac0b5665629cf190c945
         | 3 => 0x5764857fe407aa48b5abb35ff34c2cf4837431d86edb
         | 4 => 0x9a95248f549669781b3da7c301cceea6f451f2f362
         | 5 => 0xf77f02d3f3bbcabe861f8440c3173074c678242e
         | 6 => 0x16e1d9fd20ff97fe336fcf21b20113145b42d84
         | 7 => 0x1fc3403d413d8188cc98a308708cd0919e2fe
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x124bf3acd152115c60528d1f59f3e94add9979604bda04a2a7
         | 1 => 0x2df1d75e2f4f5561b81c8ee0efb3472e3971569055adf68b
         | 2 => 0x5e9583f7b774b34d1a11f8232e6cb7083b56362ae00bc7
         | 3 => 0xaa004980f754e81e47358181b2a641ba547602a5581d
         | 4 => 0x1141c3aa1fd4595a3c9fc76797e14e5bb7a2aed1c5c
         | 5 => 0x19e05a7835399dae718532899063460d2d7c00df1
         | 6 => 0x2460e4e57a36869edaa14f713e09ca86ec601ac
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2cb4139b5c1bfb03e1cf78e24a48a0520a8592d3a172b0e6e9
         | 1 => 0x60718370b2fffa42027500ae704afc8b578c5d7a981dced0
         | 2 => 0xb2d08a747d80e857a65929a79aa8cc3d07005756c0ddcc
         | 3 => 0x129682a1e27774b787698ee50676b9a0661e077d13bed
         | 4 => 0x1c6ffd487d4b6deef1a10ab67890307517cd1b0bae1
         | 5 => 0x28b02cd1c2a0fca361e95c7d362ea89c65d274832
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x5d7931e2362e70eca3bb29e0b715fefa2adecf758ac940d1c2
         | 1 => 0xb55d9e534c8ddc0bc8f82b959722c0583892025511665a8f
         | 2 => 0x1378d51efd76e9587db588e32cc2c011948a16b924677da
         | 3 => 0x1e8e99acf23779eda12c81081f0a276a63191cd21cba9
         | 4 => 0x2caa08145ff72558ede56e8693a36e471592875c8bb
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xb1826bde0c8e9bdd33ef4c9e0752268b08a60569520ac57f83
         | 1 => 0x13df1fbf6b33ff7f832dcb85cab60cfdc4aca55054e42c7e4
         | 2 => 0x202b1319366860f6bdc3027868c09dfe3597b7e424dbd0c
         | 3 => 0x30354c19b468e1a9d4a253ead5a1bf97585218807ece5
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x13ba4d136bed05669b121015076f59b3e0380e41c65beaf3b72
         | 1 => 0x212b43dee093510636eec37f6ae77b6f669b1cbf6d9cc6e83
         | 2 => 0x332cdf25445aa35d67bd6cb8e3b0c6c0288b036ceeb1619
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x262e3b88a4d24160d3c88c3eb4545756789cd91285ed6
         | 3 => 0x4fead87d6fb7f43d27a0e6b15b0674ffb710eeae7611
         | 4 => 0x31268447bfaa2f695f80795c873a88d230ae7b6b9a8
         | 5 => 0xfbc56f4e52b9a9088b414e5866c49db85783ea81a
         | 6 => 0x345dc76eebe7e0dbf1c351f080551b2e500b0787
         | 7 => 0x7f84950617b39cfe55c0239db2b021bc40a852
         | 8 => 0xfa9c2c06b39fa6293267ed32471935cdea59
         | 9 => 0x1a82b5ceb817f83cbba8d955c39315f9b7b
         | 10 => 0x284d4a5bf24a8dd9eb660b82e23824779
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x35343e41b48c5cc40cba482abb2fa4033758b15d3cb657181
         | 1 => 0xe2c6639b6425fd7ec0c547aac823d343f60aa67c31a4e7c9
         | 2 => 0x727b348c8deb4fea369d991b6178d468c2991e038cb2999
         | 3 => 0x1c097716598c5fb8686382e865f2c665330e4995929e72
         | 4 => 0x4dc9959648858bc39cb0845bf4dab4c928afac7b4a2b
         | 5 => 0xac7481b68946700f3a0bd0dac49ae7c4a0504735a9
         | 6 => 0x14359c3509bc205c190b1ccfad99dc2189293b45f
         | 7 => 0x2163907795d3cf21f37f2c6d7d33560d6533346
         | 8 => 0x321ecd5644c894660656ed9d893d362a0ce62
         | 9 => 0x45e9139b2f213ea693300e11618f483435c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2df78b291ccf7ba655f8032922273b02603eda45c072ed43950
         | 1 => 0xf7e984cce11e37b67c8775bc91a23b5bada6538ceeec6a6c0
         | 2 => 0x329813dd48977b71cc07d1f9d8f610de488d2a2c8ddf963f
         | 3 => 0x7bb8916e0da017c4b6a38e4b42229bb959426bb6d21c3b
         | 4 => 0xfb04e801ba438996e4251a5a4bf6b60c5977c96dc48d
         | 5 => 0x1bcace763e6a5d23c752c348e047d2055d77102883a
         | 6 => 0x2c57b54818726ef10fd30ac914134582803661885
         | 7 => 0x412a518f2b28b04d4723241bd99e794981f1ed5
         | 8 => 0x59ba9a5ef1cbaec0effad7f57688f4b604d52
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1354693ab4fbe1c99a97d07e3d5f6aa46e7e444f964cf7b665f4
         | 1 => 0x3ded76e89d06426770569c357202d44bb3699434a781b2d558
         | 2 => 0x94e523d7007510c3485dbbf7d91d9518f394fa69f2e88681
         | 3 => 0x12a6320c05ed7c9739608a2f6c9f9f2a64dfee95d2a8e2f
         | 4 => 0x20d695a9c579c0b8c610d82a006de64021d29624f4914
         | 5 => 0x345c2b836dc2743cc2dda42c196690dff5b99c2ce95
         | 6 => 0x4d2a49bb92d356e962a6b8929314a15edadbee92e
         | 7 => 0x6abf74327b7fa420d35b57f19c5847a21a99a35
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3f303874873a8f675fd73fc1b8663775595c2cac9aa1cb57023c
         | 1 => 0x9deda926921c1b7026d2513115ce22c79c25e91b6ebf2d7469
         | 2 => 0x1438491e2e6164397c297d59cfd744e80e5dc55196247b4f8
         | 3 => 0x242cbff508df043c050063dfda8c6c8904a134bfb1be867
         | 4 => 0x3a81f58445c98c34d74c3b6e129ecb236930a8fc2b0f3
         | 5 => 0x5765770f77e9f5b1276b550dd2277a5061163ac9423
         | 6 => 0x7a7077378195c0746b2f4c73e51701c4674602146
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x99eba50c4fcc0b598c0e99ee98a8ca627d968c191b201510c1a8
         | 1 => 0x14a85b7aeca0f9e30f4099affe3cb9faf879b1da42f305d59a9
         | 2 => 0x261f7e1643564a9a13ba62cb1d634629ef0bfad32239a0275
         | 3 => 0x3f2226c60540e833dedc0ae18b50d9eb979d3b5ab933cc3
         | 4 => 0x603536dc903a2ad028b4c701cad090681bbd8f1ccc65f
         | 5 => 0x892941c625f9a277cba15dcba757e73e236f219f4de
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x140f17aa28e940725592ffa7986ab91fb82bb06ae289c4d933946
         | 1 => 0x26be9980b074b1025b2d07048dddfc6675acea9336bdec574d2
         | 2 => 0x42437d540ced6874b0e6093f678b6819f53bd05a8eab8500a
         | 3 => 0x6790912d8ea9f4436ae54e3ccf134fd137921f41a3667f5
         | 4 => 0x96d1396842b8f719beb626f7c65dfd6b1028bececd489
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x25fe8f75ec4391bf8e6eee6beb28f530610426a6654d92297c4c9
         | 1 => 0x43c2218443a41ba849053314374596a7aefc8f4b4f76add1060
         | 2 => 0x6d3b79cc37bdd5bfc45bed31eb5e9c96bc66fdfc767bdc2a2
         | 3 => 0xa3126fe1a0397825349a4e35bdeb9b31c8e1ab2b99ee7a8
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x436630fb776e5f7067778cbabc27dd241d6b5cbe4a5e1ce8a680a
         | 1 => 0x70d9b95d26f6e78f84a7ff6185b6e1eca51c9c9a89eed56d76e
         | 2 => 0xad6d9c2c715e1033feed739189cdfb0947405e798331f1a22
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x7eaa607f3040f9a1729407a0eff28f14c47fb51a58e7bd5
         | 3 => 0x10b568086d6f17ce669955d6e4624dc2ae2252dd8f445f7
         | 4 => 0xa2490d40a93dcd4a9d257d0decdf13e17dbe5680d7c4b
         | 5 => 0x336d6f9ea3e78def9e38492b6f79fa4dcb69b6a8ad43
         | 6 => 0xa9ccdda740fce865cab223c916e2c94d0823a617a7
         | 7 => 0x19adb4796587e5f602d21b880603d0e9adbdafade
         | 8 => 0x32322768b32c3aa3acab95d9d9b55a7ed785a9e
         | 9 => 0x54908c8085356cdc7157e908d470123cab630
         | 10 => 0x80071435ee497e443aa527e6f2768beb605
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xca6538d1db31a1b6e90ef38e6b6dde2ce7c800e79b13414c0ca
         | 1 => 0x31662fd6c68d0393054c80e70d821d3ed854938502870f672f2
         | 2 => 0x17f0ef820333080515ff04d6f3c5afc0ea2897744cb81328e8
         | 3 => 0x5c5b3c5575017d3c5969d31a9052fd12069058cc605aa84a
         | 4 => 0xfdb5c5dd6b8890be97a9b531ad83006e890e7412af9b3f
         | 5 => 0x22e54a750e359f0f04cb80bed1a1ee06bf9d068d2d085
         | 6 => 0x410a3f3b02a1e11627c16a4dbd16155363cd6332651
         | 7 => 0x6aea6cbcc79bd97b27e723cc4f14923838c5e359c
         | 8 => 0x9fc9ae02462e947cd2ff79cae9356ff8f09f3af
         | 9 => 0xde01fc679741e8397de28a3f7fd670855fe83
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xa0b9f69482a1339bb284545ca73819b2f70ee24cf35c8e1de2371
         | 1 => 0x340e61cc9136be670874304e36bfb6556b343a17a9b1cd42c002
         | 2 => 0xa703ba5467f7866f4f826e425d8347fcc7b8525985fee1d9d1
         | 3 => 0x193ffc9c01be3d02d9b04ad696f0e5115fbb95bc19f9abbd7
         | 4 => 0x32d4adc0c0a42ec92cd178b0bf07f85f9d5eedc8eca0331
         | 5 => 0x597ec416ec4f20f5c4de105764be157b8e2c91d4cb2d4
         | 6 => 0x8e106871b2ccb1dbba2a8b504613eae11f737ed8e84
         | 7 => 0xcfdb7d2d0e0bde19fd003eb190b74eb1d6010c262
         | 8 => 0x11d16e834936eb86f78d977ac096f95621552b7f
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x40f0e07b5ef417c7f4aefe31bad2a03197adcb4382fe905a9fc752
         | 1 => 0xcc5db4e34075e021c9838be2d17a400d0565a956c4c4a1ec35f8
         | 2 => 0x1e62dac85f6c96611199b66ba0f94579857569af59fe5145c6a
         | 3 => 0x3c6e734de21d3af8631a1d27fc1a66bb3d0e1ffee26e119b6
         | 4 => 0x69c6107902007b3049b449f24283ff5d3d122d9dbce3d14
         | 5 => 0xa7d0a343c0fa36d7104e418843d2992c2163760224387
         | 6 => 0xf63fe346f35a54075d1b2b9f7263622f6f95299be6f
         | 7 => 0x153588cbdd72ea842a95a2e772bc5b3b362e9cdb4e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xd0d1c5772f339ef15c747e7efc60c0b1ad9ba64f9701b3d833e2f7
         | 1 => 0x2042cd853fe4abd1b4e8252651320255c4c28d9b4169a3e1d1391
         | 2 => 0x419489437ec9fb493edb5c6aba0676f374eb18eb240f08b2022
         | 3 => 0x749f95844b9fd85af21a1eabb73c64ed7ed165f3856f108d5
         | 4 => 0xbbae7643b30ac24cf2e4ac802dd23f3005ac8491a1ac7b0
         | 5 => 0x1172491da7fef1c5999f74a51d32c6c741ca72350327ed
         | 6 => 0x1859221bf3ab9bbd8f7b2fa4f8ba182264c6331958ed
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1f80cf99b54f111207874f5c3f6988f94a03ede5ab9317693ccb764
         | 1 => 0x431aa08acccfa53e7dfd678fed1241d4a801f7a53861517634648
         | 2 => 0x7b12cb7920aff131d57989fd66a4292675aad43d89108e80118
         | 3 => 0xcac6bb28f03a0f206452983f618fbd7b93366dbaf8a0c0ef9
         | 4 => 0x133a743e016aee8ee2d28ac7d95c104de428bc0ccd6a20fc
         | 5 => 0x1b4e978ba576c5c3853a3d330ee35b94df82614bdb3aa4
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x414aef71d0706d2ee50ebaca0602a70ac44f61e3e575e3d4509590b
         | 1 => 0x7d4c43e9dbe7425b1710ac44a65fdcbef5019bf7a85da734304f2
         | 2 => 0xd52988feddba2a2a5ee5f53cefaa0ae83c251ee29c9c026f4b0
         | 3 => 0x14ba727d5bc29a827c0631588bc3c3fc9caca2eaa5d347403d
         | 4 => 0x1e10e523dcb29ba12f0de59d128392c34f535e3f194ecae8
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x7b1ec101463beeaef0948c6268993af87ca65ff717b28195ac4b2eb
         | 1 => 0xda5bde67d931e8dbb01fd0872adaad4c6cdb9b9a72b276ab47d03
         | 2 => 0x15e5e27ce354ef7c23f6992afc7662745203fb4a1348976f8d59
         | 3 => 0x208eb79fb29480f9951dc6725864a41a57927424e3ccb8a9d0
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xd99ff8305692c4ad4f609804206712a4c646074c29e0f2cf8aa9193
         | 1 => 0x16a9c4557f1eb1b6e9c3b80a48036988289ab7db891a0232a4ec30
         | 2 => 0x22ae571f23b9475c21dcac2651138b5a1ddf61a3f9a2028564c5
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1aae9318c4f4a22d5ce6453678cf3d9f7f3ee9ff9071dac12b
         | 3 => 0x35bb34e6471e68f646ea64b7a7111dd25019c0d5278f78a9f
         | 4 => 0x1fcc217ba8adac2615a30359904f073753310f0e9525a628
         | 5 => 0x9dce0ed7c895ced70a3575aea132e7f6e3c55ed996777d
         | 6 => 0x1fe2341ebf3a47b111cb29ab4fbd961e977ff4298bcf4
         | 7 => 0x4b939b4a7aa9907b7d8a9ed86bd6c94308c5c23c0d2
         | 8 => 0x90f5099050eaa82eaa7e8448b2258e19cd35ee6af
         | 9 => 0xf007129a497762d5377e915aca1aa74c4ba0da0
         | 10 => 0x165ba081ad38a6ab819c7a42eb4f7a6530b470
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2aa2d3d281d8633cd49a45c0874ae7ef223837c90919d3441ceeea
         | 1 => 0xa077da3693735602c4dbe2b7a863609d12362847228d7992d569a
         | 2 => 0x4b73af645394ff516e36ad92288d2e6fbdd0dd95cbd2fbb72043
         | 3 => 0x11c91eff9a755e221a93e5a4f982e52e80f438a124be1a5f496
         | 4 => 0x2feb681e05043ad36a463d44bd5248da927c9dcf59ecaab44
         | 5 => 0x67963b637ef3656eabbf54300a3b9f5d574d083975762fc
         | 6 => 0xbdd0ac0169ecdb33f0715bf5ac24d58dc7c7ba52b57d8
         | 7 => 0x1330e64f80273d1fef5b8f4bb8a30287a21ae38eef80
         | 8 => 0x1c40bf1237bca62c2034db2da72166c881df3012fb
         | 9 => 0x26b4b41ce5cd096860e395d23ed56fbb864837d0
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2088fee71a0df4b8204f5336e61d3b3c8416b5ebfd71cfc21ec8b2a7
         | 1 => 0xa40c1b764eaf79cb695a485c3e25c5095c41aff7d289464fe06458
         | 2 => 0x202fc2be58ef95a56f63b9a86dadb7e8e78138fe21ee3eabc7fda
         | 3 => 0x4c5dc0790d32ea142c24774fb1fa34cd32d5cdbcf58163f8f88
         | 4 => 0x97125b9d3753902c5c6ced641e4ed289e29c836d2dd533d08
         | 5 => 0x105b686a7cedb488138fbda326027eaef7977a6a748ba167
         | 6 => 0x1992622a0c8ee05c15dbc4de75c1744c34c847ab990b04
         | 7 => 0x24e0e2b5688bde07268ea187a53b8797e840e5eed9bf
         | 8 => 0x31e5451b40bc649e36d60469a60148ffc42edb2df3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xcdcda9e5b117fc172c18f66d87c62be26b0baf52b1458b09f66685bf
         | 1 => 0x27953ea6e2fbec8a34c9388bfb659d027e1b705824e2457a816e027
         | 2 => 0x5c5a91349930cb30a5b2c2482727d6e4064fc46888761833e7e16
         | 3 => 0xb4788631f973587c087b4575bf5dd4275817680e2768b1cfa55
         | 4 => 0x136d1a6635b4d98f361b5b432aa30412dae6585048c9a3f624
         | 5 => 0x1e5bb7424cd8b46159cd0e1ccfa7638fefc9833baf6119dc
         | 6 => 0x2bea4c76ec114fb24dd0ded5e999eefff8019eba1e9603
         | 7 => 0x3bb3eecbfb93457c9e53df06777c577820598bee2c64
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x28ba46eea426d63371530ff531ca60a5884b9428c416e37d18daafda3
         | 1 => 0x62b4a61170e1c07137515ba272048d127a3a7656d7bd8e08e32ba1f
         | 2 => 0xc519021e9761b957accf81f3879cdaa7ce5cb0b3d6a0cf608d1e8
         | 3 => 0x158ccf1cfc583165ee4448b69caff5922d2401d07bb7e4ab5d27
         | 4 => 0x2227db612362b7affab1f246116ec7c80f762375fc7192f539
         | 5 => 0x32139fb347a85ffd88d48fbe9408414a375dbaf1d8dbdbd8
         | 6 => 0x44f131ff9a3251b3bfb87a3533af3d70ede0e38a469b82
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x61193d6777e2ca57d1ca6f0889607dd66465e9d8fe09e7e647eaf8121
         | 1 => 0xcb1ff157e5c0b4373d07d1d93cfc1be3f985650aa304c2c72c938b2
         | 2 => 0x16e5f0a13ca41b15dd6b5c2ee9b495383ff3b750de9e282843cec9
         | 3 => 0x2525520eccd5ea4f63784dfb6a1e3763158dc13c3745f53a7a5f
         | 4 => 0x378b46ebdb5727367efcb54a5cfba9c302c8ac1b6e911dc8cd
         | 5 => 0x4dcda65342fdfb5e253b69374e21d41979713587ec42167a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xc71ded7913bf46e1ba29053576e3627fe1b745a03c39b7e74eb0eb2ed
         | 1 => 0x177b7037822c35943083eebb038802059fed96c2338a6cf4760fa5d0
         | 2 => 0x27526a552090bb85378b1221e2afbf57b54398d5808ca71b885654
         | 3 => 0x3c479978e743a4196d4771401f349f480f968a2132b1e0e0b55a
         | 4 => 0x5638d9bd2925b5831c9850f909fb2e9da4c7e4843b7561bcf3
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x173ebdbb8da95c6ed8030b7e86f1682ed9b262a772b10dc6e0884109a3
         | 1 => 0x2892b627318122393b1861955c337409af786cbbeecae91b11fc2d43
         | 2 => 0x402063b786e6b23ecd06329db3ad8e0b8fa3ac3ad2f65d17095fdb
         | 3 => 0x5dfecbf842f6a5e399345fafb31b7d8d63b97606d5e8d872f214
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x28bb72233b0540570a04491aceff9b2883d665b8f1dbdd9f9697652806
         | 1 => 0x42d7bbe7506df23961846b5f8afa4aace3b7f7b82dd07d4284964244
         | 2 => 0x64d180bfa5d4dd9a53d259a54bac852c32aaba90080ed665bc9d64
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x6b95b79121220b869f2900139bdbde5a0c31a9fbf62f088e081f
        | 3 => 0xa5e746c0e9e146eaee83c6cc604a07d9e3522b518bf578d0c62
        | 4 => 0x55673de6e3105c04a8afd07318896b855e0c82f5a81451ad43
        | 5 => 0x17ca6f1daa0920c9c8217cb975aff46fb8b04ac9781398415
        | 6 => 0x4644f032d16f346a2e67f7a7d81501f4d19541c19c020cf
        | 7 => 0x9b58786ec323b24b094b109e3d8ab73230ca97fc528b7
        | 8 => 0x11b9503a71e4f3b20d75ef1951ef792fe2b26a1da460
        | 9 => 0x1c461685f76b4fca086655461f551fe138df7450d7
        | 10 => 0x28cfeb07f06aa2e355b304beaeab4b959f15a321
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0xdb2f2034c94c51770a4a6b66910451726db4028873dfb995dbd55ab1
        | 1 => 0x210edbf8a6b0b139145a702698a19d49e8ec29a5160f77eb1eebfd88
        | 2 => 0xd02db541874e8d5218c32b3777d9bc5ceb3159d04f382d51b19c36
        | 3 => 0x2bbc97c415301fff2a3786f75ec321802ebda547b71b433e3a3d2
        | 4 => 0x6c5a80c5de0215ab2a97c1cd6515cbdcbc2a2045b6848322aa5
        | 5 => 0xdb95622363f65fab5eebdee0f6208a5273f2a57c16c7b5b6f
        | 6 => 0x17e777a43d974d86bb1a4682749ee8490f039c187c3af61b
        | 7 => 0x2528f3a49e62ae1708545621ee997c349ad4e7a289102f
        | 8 => 0x34f03b608afc05797cf7a1c7f194b65ee87b2ec3b6fe
        | 9 => 0x4668f422f72579cd30e37a6379d2ad0fb607c136c8
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x68fc7c8b3dec5113162afe564982b05c53ac10e3a9ef4d6de6217140fc
        | 1 => 0x1c49ccfe2e118cfb3054527cfaad1c038763b3d55bbc318b608c64938
        | 2 => 0x4f716713fa4998a1979388967382215b9b82b35a1807b05e9e39443
        | 3 => 0xad37913c34d1de1d6bff36b2893c104b0fd2ae8debf4887af569d
        | 4 => 0x141b971af96f558acc836e521996d79a1130ef79fb52e89abbfc
        | 5 => 0x212ec74f4bd62ca61ecee8d3b205abac96f5768f179b9b23e2
        | 6 => 0x31e5502db49df0ee72233798f7863d19ae6b9cf5d94e8361
        | 7 => 0x45a61f00b462c8dbd2497072e4033f6ff95fc0318435c4
        | 8 => 0x5b85831cc124c32d3e545ef3d19b490b0ab92da815c5
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x24a7ac699879974f0ff290d460ca23ab1030a72b7d4545a45721b79b9f6
        | 1 => 0x644153e34bd4e23f1f890a03ffa67d896bfc921d7d6f598c6fbdb0cc0
        | 2 => 0xd60787b66d501538462e823ca202051b40126b48cf9bb73f8a1e388
        | 3 => 0x186fc88ce5ddf15f8ae3f38e1d207df8a94961a83e91953b17808a
        | 4 => 0x27fb97e93958fe0ddf4490725b1da51ed4a2ba004de2ead12f5d
        | 5 => 0x3c0034776b4596e18548e1e8a6895212fc17908c25a7a9afdb
        | 6 => 0x53ec3a2235b1e81caeed6982bfd39564aa4e3b906d2bcd18
        | 7 => 0x6ec35ef7eafecb949560596e11c6347c456eef58968dd6
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6b24135b2250374ec66ffd78e7268fcafd59d3a71df44f6fb41dc538c15
        | 1 => 0xebf286ce25125a19f415a4e525f2694e6780a7274ec1320ba01c59296
        | 2 => 0x1b5a0b1df6c5c7e60d7a17e97a0e22afb09e2e072f48e64eddc9780c
        | 3 => 0x2d38425986fcc58fed024dc4a7f2b02e505e0ae3e4e3245410aef9
        | 4 => 0x449827089b571af6b499a1080807189e44605b874cee84b35728
        | 5 => 0x610b87f1ecafe91dcc548d50e116a9642a078c12f89d8ead41
        | 6 => 0x81917d631c509b21ba789ca65406728544c01530f8ca06d2
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf0db6a99c83eacd7ef9a2e4b642548b42ff69838a13f5b0b3076010199d
        | 1 => 0x1d0d7cfb912861c218ae6a2693d9db0a56621bda7a3e532a541efea8c5
        | 2 => 0x3134d8928c3ce3a3202d1d82741ffc77684af469f851932a4ade110d
        | 3 => 0x4c05c73ccd21e1e8f0d93ea2201725eb9e4dd8516e1889a986b1fc
        | 4 => 0x6d5bc430f4c08ebee510ddf44abdda91b3ad5dea70a09ebc8c6b
        | 5 => 0x944c742f5926ff2a1008b77942f490ab18354a2c66f3f088f5
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1d7962e8a8ecf78c3eea31da1826e2f2a390322c44c11aa75fc9e839a9cc
        | 1 => 0x33e454343e2b7f4c04dd41152ab79f896ef1f54484b30d5d56c6f062fe
        | 2 => 0x5247483d6babfef50e7c26c3ed8978a307eb90330d0c4eae7d70bd7b
        | 3 => 0x78d3287e4389dd188588196b435430125c994f3bfa138c3d5e2242
        | 4 => 0xa6e267814b83a142bd15991e6517bb2c91436827cbc10896d78f
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x34ffe705942224573257b2200178036402431da5467a3d07e2b441f3bacd
        | 1 => 0x5715f99e85448557b516530045555f035a730a2d378d8f548a772ea658
        | 2 => 0x832f49d1552f2c80b2fa0ea7f601c31b2b947d63423f7c842a1bb074
        | 3 => 0xb905e6a0f0c6739953d5ab791b4bef4e181d0a0bc70bd8250dc750
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x59effd74cb60c6d39d00dd62f4309b3a8939c79d13f3a507b78d123fbf18
        | 1 => 0x8bf0eccb19aeeb2e33af4f01f0572496051d6bfd744d78198962d4e411
        | 2 => 0xca39fe9fd56a3beff757d5b64528ce5128b126e4ff6ee2b78c8a2431
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf10_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad10_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf10_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf10_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf10_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf10_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf10_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf10_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf10_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf10_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf10_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf10_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf10_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf10_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf10_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf10_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf10_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf10_32 8 15 16
def radBank10_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad10_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank10_32.get ((j * 9 + k) * 32 + m) else 0
def quota10_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,141925,392704962), (1,9698765,196352481), (2,925969,974454)]
 | 1 => [(0,141925,392704962), (1,9698765,196352481), (2,925969,974454)]
 | 2 => [(0,141925,392704962), (1,9698765,196352481), (2,925969,974454)]
 | 3 => [(0,141925,392704962), (1,9698765,196352481), (2,925969,974454)]
 | 4 => [(0,39976909,1701721502), (1,30087056327,35736151542), (2,1139,8463)]
 | 5 => [(0,39976909,1701721502), (1,30087056327,35736151542), (2,1139,8463)]
 | 6 => [(0,8901003,21113170), (1,12212167,21113170)]
 | 7 => [(0,8901003,21113170), (1,12212167,21113170)]
 | 8 => [(0,4100,5239), (1,1139,5239)]
 | 9 => [(0,4100,5239), (1,1139,5239)]
 | 10 => [(0,1,1)]
 | _ => [(0, 1, 1)]
def scalar0_10_32 : ℕ → ℕ
 | 9 => 0x51d6c4699558c46e10e75d2c8525b249afe4
 | 10 => 0x85db1ffe6d7bdda353d9971f4c7b1948ec77
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_10_32 : PairBank := eval%
 buildGuardBank 10 9 stateBankCell gBankQ10 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_10_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_10_32 : PairBank := eval%
 buildStepBankFast 10 32 9 7 rad10_32 quota10_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_10_32
def bankAt10_32 : ℕ → PairBank
 | 0 => bank0_10_32 | 1 => bank1_10_32 | 2 => bank2_10_32 | 3 => bank3_10_32
 | 4 => bank4_10_32 | 5 => bank5_10_32 | 6 => bank6_10_32 | 7 => bank7_10_32
 | 8 => bank8_10_32 | 9 => bank9_10_32 | 10 => bank10_10_32 | _ => bank11_10_32
noncomputable section
def V10_32 : ChainDetailed.Page := pageOf 10 9 bankAt10_32
def Oe10_32 : ExactOffers := exactOffersOf 10 32 rad10_32 quota10_32 sharedEBank
def O10_32 : Offers := offersOf 10 32 rad10_32 quota10_32 sharedEBank
def G10_32 : Mix.State → ℕ → ℚ := guardOf 10 gBankQ10
end
end Uniform2754.ChainDetailed.Product.Cell10_32

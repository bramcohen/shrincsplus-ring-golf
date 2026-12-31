import Uniform2752FinalPProductCellCommon
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ7Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell7_16
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ7
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank7
def rawRad7_16 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xd6e52ef4141cbd38c73a48bb579f8a6
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x6982cdcf86974b071d9910be991535866
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x347a3e77741c10d3f6839962043f82ac36
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb73b0fc059396cc9b843521a24c757f9a3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1cee3048d05bcb94c2e1799be51628a8220
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3dcbbcddedd9c39d790643f1a2f2d577f56
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x77250456b98c7f68e8b70ab656fc6f958a2
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x4b0a73e206f0bf0ffbb2b20da14e110089
         | 1 => 0x1b4ea2dc6c737b7644bd084460e340bf2
         | 2 => 0x4eeb9399ce58b9bd0b4175862b36e5d
         | 3 => 0x5e2c42fbd34629a78d0a4dafed1b4
         | 4 => 0x3e2b7b451aec8b27dd63af77af4
         | 5 => 0x1dd78e62e58b61b17a5f99b93
         | 6 => 0xbfaffebfcefd00327a6ac3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x23eabdf9e44c14ff55b39234822dcd7b2c83
         | 1 => 0x45096aa636be85c0bd336bb631f7ca0d14
         | 2 => 0x42ca9422ea55bb1257518c5e935ff412
         | 3 => 0x31706d120e75316381cc4aacdbf6c6
         | 4 => 0x1b17ae90e255d655d6ed85ea3c36
         | 5 => 0xbe96d544bafb395a5b1d51791
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xedb54e69d3f4ada796af01f5989b6aec18a4
         | 1 => 0x12442583cd03ca259238baef27854105dc7
         | 2 => 0xe0714e9f7b54af1bf31c9eedd29ecfa1
         | 3 => 0x8c23f89ae17c223af7fa6f6a3a1cce
         | 4 => 0x462427443f7ed16a5944ca266145
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x30b7fc02ef767cc34bd2f6ae4ea41e3122b9f
         | 1 => 0x2ee673096c28c5c3b69762d4f9c1956df8e
         | 2 => 0x1f98bc323b7949d2c8b126e7b142ba79e
         | 3 => 0x11cf9cb4255c560ebcd3758b869e7c8
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x7765cba3e4dc1d6e6a31092e768e6be81bdcf
         | 1 => 0x61c1042d24e4514ecef45fcdcdc46215083
         | 2 => 0x3bfbc8bde71a4686a1f5e5c1c6343a6be
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xfa92b8d58e9198000165c496932cb5bbd825d
         | 1 => 0xb5fccf684a159f782741b135df888396385
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1dd9da8491272f181bff5e0b096f9359911a06
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5eb76d6ce8bfa7cb6b81f0496d686aa8
         | 3 => 0xde771361b8eaa76dcc2b5b01bfbf6f6
         | 4 => 0x8effc071c1b30b4411e41c6ab254ef
         | 5 => 0x2f1697dfa6e59670aeca5380733f2
         | 6 => 0xa0759034e03495d1151719586d6
         | 7 => 0x18ea7b961f03e4d98c2dee5e92
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x81e29fb0bb8aaa4b444128e3a5c3e5d189a3
         | 1 => 0x266410871247e54695031c8cda2f1aae22b6
         | 2 => 0x14a3bf7cc5ddf554ce5be6d8aef8dba5e6b
         | 3 => 0x53764433af0d1eb71e23b8b9d39c741a2
         | 4 => 0xeccb596d5b23e0f248d9ca694944a4a
         | 5 => 0x216a58d994a5302d8871f21aee3149
         | 6 => 0x3fa588fc0b3b0243827eead0ff57
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x7d71ff0082be1af418aaa2da413c2b7fbcd336
         | 1 => 0x2cadbf571582e144bcf9a50fe11d590f2d73c
         | 2 => 0x96778264e42e687b07bbcc1967d8349c356
         | 3 => 0x1784b50e6cdc59e7f6105f6b95a2b45553
         | 4 => 0x3093f42417d880217cee3f695b08e75a
         | 5 => 0x575d0889941cb48a5977865845124d
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x372e47dbe441ab4aa0f5ba491929592418747e4
         | 1 => 0xb6f5423bbfc69ad0e09c66bf1ce9b54afb0a8
         | 2 => 0x1c2694d6c5cb5f607f596e541c559cdbed3e
         | 3 => 0x3978a184e0f1b573ec5844b11af43eddd2
         | 4 => 0x66c58f51125536378680cf3a84f57c92
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb8c9ff6780b67a392d1f45ecb52f26a897b43ea
         | 1 => 0x1da089897c468338f411f01b9235424c93aab1
         | 2 => 0x3de8102dd9a59d208b2345f75718a4530797
         | 3 => 0x709200b7318bd8df970c22bf70d1e92ac9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1c9a6531e4bfcfc78792bd3b531f4d08fee5a7c3
         | 1 => 0x3ec238f8c76b675b009514299857dc9fd587a3
         | 2 => 0x75d8e1beb5c5485ba6579a34f69d4cbe3b80
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3c6926cbd505940879f628e84765b8882665f526
         | 1 => 0x76e2210fe37480ee4101b517f6be9dabef4150
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x73a557b92eac05b0bae264c81435dfb9b89ef191
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1779c0fa9c29b5e6a3bf93dc3b8de49adc6
         | 3 => 0x3707bd8b279013bbc27b08b77919542256
         | 4 => 0x235c4cee7ef0141df911f37c8d3af4d03
         | 5 => 0xba4efd9e59bab9f56d2da277d56fc34
         | 6 => 0x27af35335f7a85f92e5f8ea694d2cd
         | 7 => 0x629c96adade116eaec89e065c074
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x203137040b83bebad3038919b0e0ec55c3606db
         | 1 => 0x980354c766de3d59bd94e835788eb5d2d57927
         | 2 => 0x51a957e4ef2b59cb795d7c774367a7e7eb667
         | 3 => 0x14a37911198a30992ab716db8fd1ff415a10
         | 4 => 0x3a8fb69f2b80b1a265541072bf5a520226
         | 5 => 0x843dd07bfcefffc048e980a356bf29b2
         | 6 => 0xfbeb4d82a54bf402081e6ae4d5fae3
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1f0a7894073fb30ab8aeb45d1e11c72fd980ce7a0
         | 1 => 0xb0c6df91865e165183112d8ddd2d0e2ed32bf5f
         | 2 => 0x25351c0f5717788df4c764236592027981f175
         | 3 => 0x5d0f6e4d483e32bcbbf3f4e8152292305dbb
         | 4 => 0xc03ed4b47b286d73f32f1ca2a570022733
         | 5 => 0x159c95f9ff802c10de7a3e8028c0cb71b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xda5a6485b4f9148661ca98ffc43a4446bd0175ed5
         | 1 => 0x2d3defcd5b88b0fb55a2ebfa594fc981ce5b4a06
         | 2 => 0x6f62f43c00643641ecb2af4b624521700e56fa
         | 3 => 0xe36e7114e4adead9dd5748e76b8dbe950cbc
         | 4 => 0x196c1880a422fc92665b55d5467a2dcfd35
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2db25bbe409821291245172a890c0fac4aefa160e6
         | 1 => 0x75399cf74e2ffce27ac39e901d9fd93d1245184f
         | 2 => 0xf4f8b1179cab06ea45eaf29d72d127e85b5e24
         | 3 => 0x1bd83a11407ae470a8d9a10050b7bb009d498
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x712c6d96ee442125edc412833719a2121af0796a11
         | 1 => 0xf8552f7ec5b2c7e26475aa123de36c0ac8307007
         | 2 => 0x1d25f41988b77f96695b9be2d1d1c4e940f1709
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xef0951ccc1340af25261137fb7ede7a6334ea0e9d0
         | 1 => 0x1d672a2e5f2104f6cd287174d29a8de3f6ee4f1b2
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1c99e714def6c81a317dd876eb8e22f1fb272d6fcc1
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5d1b273fc9cd81b94e5d57d7be2cbd66928f6
         | 3 => 0xda39c55196dccdcca958eed2a0aac4f2a7ae
         | 4 => 0x8c389155906aa9dad24f87751896ef10bb6
         | 5 => 0x2e2ccff07cd939fbb35d4819da032f467a
         | 6 => 0x9d5e508ccad36da9852e007b4ec02f10
         | 7 => 0x1870c6078e46a0825bbdc7a08939aeb
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x7fad4dfa399805814bde228fb70adc13edde5d690
         | 1 => 0x25ad5a47f4b71d725cf0152e574a409ebdf943f3d
         | 2 => 0x143d382b954c3418fdfee54161443fc4c9ee772c
         | 3 => 0x51d76bcbf1df889c881d615c97fea2d1e0bcc9
         | 4 => 0xe8397c340c1464f7020c6e3ca46c48f42021
         | 5 => 0x20c680bb34a91ff769915dd2cb710cca0a5
         | 6 => 0x3e6ffe42be65e4c829bf3226761c0f310
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x7b18e2256182c213936ee2937755b997c8518bb80af
         | 1 => 0x2bd0119ff9626e0e60f390585d7a06c9ce4f76c841
         | 2 => 0x938b784a84cb1d53f405e1a245cffcbbdb47aa9f
         | 3 => 0x17107874078aaa8407e3fd9e1262106fe51cd73
         | 4 => 0x2fa5a6506bfa7f1a43c8690106ca5528e989b
         | 5 => 0x55b3c26af22cc0b6b12e2726c4ace71fd13
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x361e153c5074c102db9b608a1d9a9037d5786bfafc0e
         | 1 => 0xb367c0eb4e27b87d6b6c2ba55782639c471a8b3872
         | 2 => 0x1b9b380cce2988c63edc3f8d9d32c8660f2b4ac81
         | 3 => 0x385e1bb6dfe8015d0ab2086a4f19f1e8ae88f16
         | 4 => 0x64d021e72718ee69b7c513acb1910eec2d59b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb5359079d98e7305561980d910e33e02fcfa33d7138a
         | 1 => 0x1d0da5c9e65a7dcc983ee95b9fe9f1efc3575bceea6
         | 2 => 0x3cb6f2b8aac7f6c0a1535b271dcc25d6ccac9da61
         | 3 => 0x6e6b34063875c26c759b2467e32d5e298bfd2b2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1c0c978c5470e6a8d8b61eaebf7f136978773c3caefdf
         | 1 => 0x3d8c2d207f8508ec309e6168cc7afed0e6547a077ad
         | 2 => 0x739682a01c7a6587540436e2f9798208dc8cc1159
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3b3e52ffa6a2d47c102a66d2acfec9715dab8651761ea
         | 1 => 0x7499040f826394fdee98eb59c61b0b13458d7d4a2be
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x716afc43176e1703772b73747b875adff163dbc6beb56
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x17144ac1453e917ed43068e0d92efb891b88b1bd
         | 3 => 0x36180875d7a436b4cf16cc26176deeee02f5774
         | 4 => 0x22c1f0f448b8c957736351280179a7df562346
         | 5 => 0xb720da7923e82f80062fdfe4881f624eb89d
         | 6 => 0x27019e789da114d2bf1146e5cba0d79c0e5
         | 7 => 0x60ecbe356ffb839c200ec77076da7b77b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1fa6151ad6b1fe247fdcff38e3631ba5492360fd24cf
         | 1 => 0x956e587cfcf3566b315da43da4a5db4b48061f6a4e8
         | 2 => 0x5044fbb71d1c6a34202817ab00878f0af0c346f295
         | 3 => 0x14494d97ec9e68b1f8211c09b6b9ec71f050aeac5
         | 4 => 0x398fa06c34eb9d580d39a18ff66ac64fe13150e
         | 5 => 0x81faf7613776f6724be14e7d615d7c2703c59
         | 6 => 0xf79b6201948fd60dc0fb3b068cbe3cd7eb2
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1e836ee1e96139da94d9ab816aa1024462791cf3e4b0a9
         | 1 => 0xadc37be3f26ec2f3fca2675590efc4947698cd26a07f
         | 2 => 0x24928dd05f4234e2db70ceb6b9da23cf1b4c1e1fa9b
         | 3 => 0x5b787ecb61c77b7fb5b636b1388acef585489acf4
         | 4 => 0xbcf5634264c8d7abb94b06a4e7cc76cb9dc8f10
         | 5 => 0x153de4de2b72ba5ed670ab6625fccec810a6c0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xd6a2171b36f3baf42c82d65b4c9abf3116ba9e6e02d252
         | 1 => 0x2c78540387736860473bbc848c877d203e87a564be3d4
         | 2 => 0x6d7bfc47644d34ce504f6cf4e1172c28c9a0c58b931
         | 3 => 0xdf8b3eaff58526b35d27ab2979473b9320674837d
         | 4 => 0x18fcbe1034d9c094b0e5e0a177c6a2c5ef846751
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2ceada0cb5de54141ed70281cd4f52d1230ff78e319de22
         | 1 => 0x7339460ac32ff7de6ae81a27450ee47840aa0d081e728
         | 2 => 0xf0c914a1b95133e7b757e5f8f4ea28e44fda7db91be
         | 3 => 0x1b5e4ee786380ba877425c8ef466949b9fa23a48c8
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6f3dfcf25f6739e66f04938648e975dbb14bc231c812848
         | 1 => 0xf4173db7cd089dc759eca4d48378b73733e7f2ec387ba
         | 2 => 0x1ca6602a62fc0480972decaabdfef9fd9d36ce75497d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xeaf46b419cf36fcda101269b934ada5c95f306953010154
         | 1 => 0x1ce68548cfe9d2e24173dc58b8ac3b641b7a5fa4e82309
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1c1cd0777d3bd8ff93238d70f9d4fd9d4f20cd5fdc3bff91
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5b88ff7ba8ef502b849f9c2a539bb3bf4d3659f267
         | 3 => 0xd68dcb9e629ba30f8c8a4feba806ebcf64d3259e1
         | 4 => 0x89d3d13abfd2385b9507f2ca07c88ccc64ccd0a3
         | 5 => 0x2d5e65b6d70f0dfdfebc57ec7b0f73c0007a0cf
         | 6 => 0x9a8ab9bf38f5a767f8f164c3f9e354c8c0321
         | 7 => 0x17fca6ba14894db0bcd3029cf62abef2c5f5
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x7d863abd577dfa5e187e6a9e014c49bacbb15e561a3fd4
         | 1 => 0x250af6178c526be6023a23b0f089166c06270e92291854
         | 2 => 0x13e532d7a8448e95746d38a86a124cfe654ffa259cc60
         | 3 => 0x506b827b25d6b4796b05403b302f3e9699a55ac4526
         | 4 => 0xe4161de099b60804d5fcc9ee01933d3387ebf7777
         | 5 => 0x202ccf474d1c47fad346397e795e25db5250c180
         | 6 => 0x3d427dc0fb5691f2a46ca18dc5af5d3de93f45
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x79066a10e4493414c721500d83bf91aa1861c47f68e76620
         | 1 => 0x2b1163bcc8dc123e6ff77b3fd66c09a2ae139bdca5af835
         | 2 => 0x90fbe26f928bb74c9d75b3a924c9fe528256e20dddeb5
         | 3 => 0x16a760a8192263c90a57a37336f36967884f76d02ef8
         | 4 => 0x2ec69e1f88fa74514ff6942e1d0e88c8ee2a8661af
         | 5 => 0x54173b594e45740ef3b5cd3ba844be902d278418
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x353308e1223c4eb25f35e00730c718181e3e249e70fae84ba
         | 1 => 0xb04e59a478d06d3eefbd4fa6d851269abf6f2273c1db9e4
         | 2 => 0x1b1e38b183a7de9db1a73d0147e5f094507848433681b6
         | 3 => 0x37582cf55a81cc6e957467bd71c0bc81a5676f14e7f2
         | 4 => 0x62eed46d8b7407b5eb198f8d8fb5e716e9c3d8c971
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb21854479b4b704b21a6d8e803c4f12ee474a6a691da73124
         | 1 => 0x1c8b1e1aed0f7833b43f7df13715a96a11be43edca32e82d
         | 2 => 0x3b9f646ec8534b91990b08b3e9404ed6e1cb5d3dc00aac
         | 3 => 0x6c614dda27d6b6c5beb13187369d407d6eb4c4c8482c
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1b8f7e21ad3ef02bc9a00defd4c045c8bb564fa154e842d76c
         | 1 => 0x3c73768a7fd01aecd14a592b00ce89d38ddc51b0a6bfaf55
         | 2 => 0x7179fa1c410758575849215e1b5b403ed3609b9a3f5538
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x3a3279381dce49e0578ffd7c01c8b024e220dd449f2df8c12d
         | 1 => 0x727d7a84ce2f04553f9a2b11702b929998a72f46a6ea62ae
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x6f633fc0ce04bb2f019c2d48850cd12fff917e83463ed7813f
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x16b4282fb516047af73b074de112a424cc1ada8babfbc
         | 3 => 0x3540249d86e4f5b2ae4b7e0e2bf45adb5c2ec5375c4d
         | 4 => 0x220a97a5458628cb165afa355c9cff9af60f2b90eb4
         | 5 => 0xb219b9b51a28dea268603d7d03c3aa3bd1afe8632
         | 6 => 0x25a817c8777d9ec2a3a377bd680474c165312363
         | 7 => 0x5ce4a115dccd864898f6cb70cc110a619cbe67
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1f1a2b73bf6a450e4b7e1d143613d2c07c53df7138daad68b
         | 1 => 0x93140a0afd4d7b80fa43515ff6d3dd326c206164af89ed4e
         | 2 => 0x4ebfa3e11a8ea110273a519c76e8a862163226986317587
         | 3 => 0x13c27b47ff7d1a2b3be783b3f0506d1a317052d4399b65
         | 4 => 0x37aeb824b1cdf5bc2cad21eb666b18829b21a32200d2
         | 5 => 0x7cf1e78cef8f4206d7bf4a7046171cf44d28430dea
         | 6 => 0xec9d19290985c99b7e0d2ebe2c619ebc43058ea1
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1e08d231af7c090781077d9f5670d2a0b30619f95b6780f29ac
         | 1 => 0xaa6df92cdd6b85ee5e58aba884447738a633a636934959025
         | 2 => 0x23a20e3b7a2bf3330872e116a415e0c58a10b7546e10aec9
         | 3 => 0x58835c8f9ea1c291da0057f12eb3ba047eb46e25053688
         | 4 => 0xb5b6e005aa5aa62466849fdc7c0499d4bff5e3d2d042
         | 5 => 0x145003a4f98f91d5286e2447d2734604c1369a9b245
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xd2ab75d962612076e3822a70057d898c8215beeca04706f3a88
         | 1 => 0x2b64b6469240654dd7dd6ad65e5315de2a78c6740dd854b364
         | 2 => 0x6a206231cbe247bd7b58e9321a942797117b1dc5ef9a24bc
         | 3 => 0xd755e145d7447928f8cac0a2e811086d3750f7d555174a
         | 4 => 0x17ef09cee2eae05122abaaf012f1f540ad5e525ffcf4f
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2be78f846955a0deaab36cb6e1913c952d6f5838222f9008d172
         | 1 => 0x6ff000ad54020cb3172539b2890c5de1cf7793c2cde207f18c
         | 2 => 0xe8761c2e879e497c5046eacd11b725c13ea008c54719c371
         | 3 => 0x1a450fc2055d11c3c94915d6e834eff95eaab1d03ed4c2a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6c4dd12fe1311203c6f5b1e2d08a93e86d562d637bdc90416f8e
         | 1 => 0xec3adcc3a13c7e4f2341af4f4d03b2b5921add3dfc1a2ee355
         | 2 => 0x1b90ba1e81729fde77f1472f5b6eab4894b98b5b82498e024
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xe3ed41e8e17976025e50cadadeae304e08594060eacafc22dc16
         | 1 => 0x1be045f5fac05c1560d0acf2e017910d55ad96ecd680ae7fda1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1b2ea0ac0ab59b23cd4140be7e883c6c332ca7b3d7133e2a99e25
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x55b7a877af53bd1e784e3068000ca5a7e7baace7a2cb2c1
         | 3 => 0xca89965a61300632dd88f27373e801e3fe0565ad2004ae
         | 4 => 0x7fa586bb472a1669844c6f47de4541f1d84d3a3d73f0e
         | 5 => 0x294adb2c4de54156d353df5713cd8404a2ceb687b28b
         | 6 => 0x8a8aaa00bd381af201f4ba7a30c21a1f15d02e7080
         | 7 => 0x1537d1a010bb738bede28d0c0d0dd488c301c9880
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x8707b4986b6d0a927e6ed08e343759a35084f42dfa0faf1c444
         | 1 => 0x2494dde64b12c1cd9850b5242a0ea74465f4172c35f940105bc
         | 2 => 0x12b732bc1e7a082d1495fb05dfbbbb73fb68d1328e949aae40
         | 3 => 0x49e650362b6ba5be8aa79300b13593cfd5b7ba158f119c45
         | 4 => 0xce192cc19adf842d1294bd9c56c9fade732de56c88209e
         | 5 => 0x1cae7df354997298cfafb82fd5a79792e23571241162f
         | 6 => 0x35fa7a6be14d5552d982bc9db6c08d317dbfddbc77a
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x77d73cd30a7c563b51624dfbd0dfe993a1e9088529562362bea08
         | 1 => 0x28ac7f3addbcbf7f1e7831cdb2edf61d4e4f3e765c09a7bd2a17
         | 2 => 0x858e3c2e17c9f58d31897cc5917e48baa59fd48e42d5621826
         | 3 => 0x14803109908a4f2107afcf23521130c158bcfa748f42e0575
         | 4 => 0x29beea28cf59ecd1b914ad98f28816dba3986f3c485509f
         | 5 => 0x4a2fe9589ba01586ae9c9b78789312067ce9aeadf5445
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x324a61d832ccde11ed700554f2f294cd0450438a2eefa08c8b1963
         | 1 => 0xa29b7f87358e7083b7a4b63bb66f99f10353e42fe987c8e32ac8
         | 2 => 0x1894932f97f6f0d1f97239613b129e5acfb4f448597672bc071
         | 3 => 0x317ab9d04aa55748ec19f133f07f30b30f9d758ef147cda48
         | 4 => 0x57712a6bf3f62c8818116727e2e95de0daf13dc09f59514
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xa4c7dc4f0765b1fc0a8c1a1d06ab23d3b99bad5f0f8602f1d4fc07
         | 1 => 0x19f42a9da949c92c27b7eb87b8c789e4a89f777f798fd9653d1a8
         | 2 => 0x35777659488dd4bf56250bfeb2fe62fb83a2c1f45de49a2f240
         | 3 => 0x60115ff6cb900ce0f900fb55ca5555618a34dd890eb360ffe
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1929b1a07b5964f84251c9d54c232b9673d32994f14f54b97028242
         | 1 => 0x366c1fd77b56759700c36272a600590b466ccd72aeec2b0d0956f
         | 2 => 0x64f3d7adba711bd6cbc30a7ff2c1ca678a141510966567692d6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x349f35e5c69a119a41e76cf865a1057c69578f70839897f338e9849
         | 1 => 0x6646e360dc768eff64e13b60a524299f7ebef7d880719b6f2e013
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x63f0c130331954b0d12ff9da0f2731087794b2c4707fcbf00f15dc9
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x146964432d782bbeacd8f68b9dad6cf62f228fb6628a1de1f0
         | 3 => 0x2e32071e3d7c39b1ef6b80d2a0669ed3aa16544ff7a743d5c
         | 4 => 0x1c5c076761b87c0091a6abe8c7dc76dd25850550e116020f
         | 5 => 0x8f36c1964479f4d783797b84ebb13e79ee13ee11755a7f
         | 6 => 0x1d4bc11ec0f667ff7b1bfe806e724b22f0765a89c4057
         | 7 => 0x460df09f87bdf9a66d87276ba3ff9986cfcc411e88e
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2033156041a13ca35354de965ac9d24547dac2af60e9bf10c9db4e
         | 1 => 0x86a1b96af9c0fa101735b2c619843bd4b3c6ed205fc31e69cab53
         | 2 => 0x42eb601107eb7b96a66979770031502574861140d555d47904de
         | 3 => 0x1018e05e6de578cf0c29f2d4a4889f1b4b3439780a5ce358735
         | 4 => 0x2be104d1e4e01b30703d712a6e508abf445d6666bb6014b68
         | 5 => 0x5fa7a1bac1e1988287eee7e208efe0eaa4d355e448604ee
         | 6 => 0xb06ce827e9f19058e23a5842aed7f24c410f8b272ab09
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1b7f0ce6ce4996be438bbf365b47670654b683a99b992e432ee12428
         | 1 => 0x91633a7b7891f58188f011784748be00d5eb974585c15425e3fd81
         | 2 => 0x1d1deef3a99d4e88918857376d6cca45a6f920d557d33aad7eecb
         | 3 => 0x45e6ed383fbc75fa9788c8c95075b20504631d1117c20107dbb
         | 4 => 0x8b6ba541587de29a31fcb41a7d224372cd048fadc88192d7e
         | 5 => 0xf30cc001012332b4e6594c34d208b29842184894fae2557
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xb4bc3478548b9959e2fa91ef8e33078d6770e8e03372c5c559b266f9
         | 1 => 0x23a69883348aaae2888397a5ae4467d6c6135b7ba8e3d7d69ec22d8
         | 2 => 0x544cb0a6ec63e3a5f578420574fb204c49405146e4eb000534bf3
         | 3 => 0xa6315f563c101704eaebdb4d4d3a72dad4c2ba32fb77ff49df2
         | 4 => 0x1201f30e8eb73235426b434f194ce40bd6d56643a3ae2c25eb
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2465075c7f61977c876d5420cab1835cdbd5d18b257147db44d2970ab
         | 1 => 0x59b23cbf4f839b28ae404f4f1a011f48d34c295f315d1db3843af3a
         | 2 => 0xb4f1225f74f08f261486973c78225ace5f309244d5aceab4193f5
         | 3 => 0x13ed7b980b52c37f7eb29170c7687a703b2300ee3712328481b2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x57ad397b90db784f3296f74f8bc67647c2849cedbbd9103e18e34b2c4
         | 1 => 0xb9b905706e899f17041638ab79806b760173ee438fa6af3a2a00062
         | 2 => 0x151c7fd7fc4e5d4908efcc31c50a63db8d60c72354c74c48950eb7
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xb51aff2c5d66503a83341d9cac87410a7c23552c3b504a233da36a524
         | 1 => 0x159262bd4f417dfdba43543b607f46635938dfedbaed74e1e83240b1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x15426f0d9fa678b7fce67dcfe77ec23b2616889170a3866faa5c71dfd9
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x63c9ac2f4f33e03045532ee221f1529033d14d1020446ddb1b5f
        | 3 => 0xa069db180e36208b7be8a454621b9e31b18b848582f9a638fbf
        | 4 => 0x539595679b52f284b0fedf0441a0935ee7017e6cfb43e1d1bb
        | 5 => 0x177473067e4275492ce088250d156664b9e8d27220bb29531
        | 6 => 0x45934bd03318207dd802e5db05dbcc8831bc1c94f52a8d4
        | 7 => 0x9a358b7de5e5301571d4c5167e96a5917fe3f9bf10c29
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0xae155067a6e7dd774ddb10f8edeaff7d1a26fdeca9b46cc9e8b55cda
        | 1 => 0x1f9a9634e9c27d8f84d0094b96a9432b6aeb059f8fba65ba915ff2ec
        | 2 => 0xcb8cdc0bab41022a56b9bc1e8ca58beb5f0ba53ffa0a94cc1d8698
        | 3 => 0x2b1317ee38524f62dc9ae92c713f174a025a18069eaa0bb8ec26e
        | 4 => 0x6b24952883c7ec0801b40b81424a733a3b0e33bf2bb86b26678
        | 5 => 0xd9b6495d0f25f77d4a06ca910d430bda57e47dddda4b9751d
        | 6 => 0x17beada4f308b8f749b38c3851f4acf34364e482806e78f4
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x64dd7c7e10d0198841e402e262a1ec43a4cf224e5f84f0134bfd36afe1
        | 1 => 0x1ba9f3db8841143ab70f798eecc40dcc318faf8e1f17fa13f93267935
        | 2 => 0x4e3f5772b3f2675511861df08da93e50e496867640a8059958337d3
        | 3 => 0xab44beeacad42f9e7cb6fd05e7a6eca0e4532883e657aa7f0fd77
        | 4 => 0x13ee9ed632d44e90e9413215de7c7d6d242e21b7417dd73cb616
        | 5 => 0x20f3e775681e311a487976b02278cc66669916be5dff40bd84
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x23beb6b64890dd7e151a4952c44259174fd9b4aaa8e68f39724546207f1
        | 1 => 0x629d671a04cd88f1999c342c9c286c27ea9b86a6b95295f3e0155edd8
        | 2 => 0xd3715759766010b13a5f0c48d2ebae1858ba138a7489e6783fc9871
        | 3 => 0x18351119220c6081ccdba11d5327d04a37cd62a72a54f4205d2cc2
        | 4 => 0x27af2b3082a7a232b1c309a9f6612cf78b1ba7a386827fffcc58
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x691e35bd089bddfc467c168b41127ba22e836121399fbf31eeea4a7978e
        | 1 => 0xe8c61bd1fd43d3faf19ca4a26c353c9aa0f4e79784711fcbf7a54ff1a
        | 2 => 0x1b11d9fa4d2b454145e6154c651de379adc62e3ac864e2a8ec5291ec
        | 3 => 0x2cd9a46e0648cfc940557fe4c7580edd37b59efce5d3ecea7c0f1d
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xed20fd09a5c6965db14806c5c9f00a4eaa7b8686611f97ee3839ccf1f05
        | 1 => 0x1cb7b727dd54cf9f4c19b557c1f8e8b6c539e82b538dc9c63a6f4177bd
        | 2 => 0x30c2f3756e43df5142fe20ae27f98c752f2fbb5cc17013ec8c7946e9
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1d15ed5265286867ad06d654de7805be4ea6a886ab2f40477a7a439471d0
        | 1 => 0x335dfd2e2141f962102d9a0158d0c3c5461f6f8c6e80ff8d25353c863f
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x346421aeb45d24b9f31baa191ccee5f4967ebac411ac4aca1ad04a020c37
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf7_16 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad7_16 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf7_16 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf7_16 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf7_16 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf7_16 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf7_16 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf7_16 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf7_16 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf7_16 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf7_16 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf7_16 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf7_16 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf7_16 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf7_16 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf7_16 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf7_16 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf7_16 8 15 16
def radBank7_16 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad7_16 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank7_16.get ((j * 9 + k) * 32 + m) else 0
def quota7_16 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,140110,9884979), (1,180771817,365744223), (2,2128,4329)]
 | 1 => [(0,140110,9884979), (1,180771817,365744223), (2,2128,4329)]
 | 2 => [(0,140110,9884979), (1,180771817,365744223), (2,2128,4329)]
 | 3 => [(0,140110,9884979), (1,180771817,365744223), (2,2128,4329)]
 | 4 => [(0,88826,253461), (1,164635,253461)]
 | 5 => [(0,88826,253461), (1,164635,253461)]
 | 6 => [(0,82,97), (1,15,97)]
 | 7 => [(0,82,97), (1,15,97)]
 | _ => [(0, 1, 1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_7_16 : PairBank := eval%
 buildGuardBank 7 7 stateBankCell gBankQ7 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_7_16 : PairBank := eval%
 buildStepBankFast 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_7_16
def bankAt7_16 : ℕ → PairBank
 | 0 => bank0_7_16 | 1 => bank1_7_16 | 2 => bank2_7_16 | 3 => bank3_7_16
 | 4 => bank4_7_16 | 5 => bank5_7_16 | 6 => bank6_7_16 | 7 => bank7_7_16
 | 8 => bank8_7_16 | 9 => bank9_7_16 | 10 => bank10_7_16 | _ => bank11_7_16
noncomputable section
def V7_16 : ChainDetailed.Page := pageOf 7 7 bankAt7_16
def O7_16 : Offers := offersOf 7 16 rad7_16 quota7_16 sharedEBank
def G7_16 : Mix.State → ℕ → ℚ := guardOf 7 gBankQ7
end
end Uniform2754.ChainDetailed.Product.Cell7_16

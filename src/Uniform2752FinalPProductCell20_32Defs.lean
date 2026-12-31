import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ20Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell20_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ20
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad20_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x6b3dce6c04e22c71cf6cc583036548aea
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x228f5794650942b9509dd6a7cbfce2ae479
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xe9339dacc3804bc58dc774640cf83a7fbc2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2fb420bc3058e5d6b9ddebe30eb407ddda03
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x73f969d9f8540de01e76b99a94d34fd00836
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xf10b983fbfff2eab29f4ac8f7e30ef791fd2
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1c6e42d8b83f24e2754581562d242e213e4c6
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x323d73f90078aa0c57171643461c7ecbfd4f0
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x146149cfbd3878bd368fbcc7992c95be2e9b
         | 1 => 0x10c46db73cb700ae37c3222181bd3e2b552
         | 2 => 0x41a99b6c1a09fd074072ebedc13b561a6
         | 3 => 0x81ddc6950d714a5485357a01a6be2e4
         | 4 => 0xb6131863df6598c4e4369e75ade25
         | 5 => 0xc094c2917cf33b09bf1999baebb
         | 6 => 0xa7bb460b3061a82a5bb11aa3d
         | 7 => 0x802a47749d61727e6052cc3
         | 8 => 0x5970d73c7d472cb79a019
         | 9 => 0x3a7b1b0abd500c3b8ae
         | 10 => 0x246ea73d2ec53b29e
         | 11 => 0x15df4c41795e5fc
         | 12 => 0xcc16ffa95920
         | 13 => 0x7449443059
         | 14 => 0x4102a6bf
         | 15 => 0x23c677
         | 16 => 0x136e
         | 17 => 0xb
         | 18 => 0x1
         | 19 => 0x1
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x78c9e792945321404bdf81724b02c90edfca3
         | 1 => 0x165ee421a4431cf1ba84ba83e62bbc767134
         | 2 => 0x26fa0613f16be4a752e2f80e21f35fe3d6
         | 3 => 0x337047495d96d95a69db4076b613d40f
         | 4 => 0x3841fbedd7b0f2a4dfe2d706f0fda8
         | 5 => 0x33bb426263a1ba81b9e89dad9de1
         | 6 => 0x297e9da930c9f56fe3df0ffa6d
         | 7 => 0x1e1aeaee11e8426c562ffcbe
         | 8 => 0x144b934bbcf35f39ee157b
         | 9 => 0xcf41518b096306f7244
         | 10 => 0x7ee0694acac3b577a
         | 11 => 0x4b2f17f5e84ca79
         | 12 => 0x2b696812b3ac0
         | 13 => 0x188b3c0c273
         | 14 => 0xda31f9b0
         | 15 => 0x777aca
         | 16 => 0x409f
         | 17 => 0x23
         | 18 => 0x1
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2cc1332b1e6df8e56e3d298e9fc14cac479f28
         | 1 => 0x56f909b461026bdcc172a481c79aabd41907
         | 2 => 0x76a1b16b4594b104f4b30fb44fa2d8483c
         | 3 => 0x83c976a6af818a09e2b4084648df343d
         | 4 => 0x7e59187faa71b83698f540f821272d
         | 5 => 0x6a5ed8395d14b11668b052a50220
         | 6 => 0x508f097c70255d8420721add6d
         | 7 => 0x3840241c3ee5e27bc9313840
         | 8 => 0x24ee127dc6fa5bc4473c94
         | 9 => 0x1720bd7834a7d65ae6f8
         | 10 => 0xdf622110322d10e2c
         | 11 => 0x82f9064e72c1a55
         | 12 => 0x4b00df5d43c90
         | 13 => 0x2a20f72ccb7
         | 14 => 0x1748e34a9
         | 15 => 0xcb1fe8
         | 16 => 0x6d77
         | 17 => 0x3b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x8acc332597272663dfd39877050579a013a710
         | 1 => 0xd6ca8092e8be1c2ba3bc9ee5a355b7a83a20
         | 2 => 0xfed22e56e7832e3c48074e6bf8ba336c7d
         | 3 => 0xff842061cdfaea3a18960d13de6f0de8
         | 4 => 0xe1eb65ec51c6c5683b43402a90d0a6
         | 5 => 0xb363bd0ca7870878752bac16b3f2
         | 6 => 0x826f4f6e83563d9352efd8d2e1
         | 7 => 0x588299fb693e48fb345ec77a
         | 8 => 0x38edc47d9ef81fd6fce472
         | 9 => 0x231df85caf28fe17cab0
         | 10 => 0x14f531554e9f5d2c20
         | 11 => 0xc2df9621a518fd7
         | 12 => 0x6ed1e476d0158
         | 13 => 0x3de5ceafd42
         | 14 => 0x220ddebc7
         | 15 => 0x127f0ed
         | 16 => 0x9ef9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x147f4c9ac2fd9a18811b899624ad4192b9f27d6
         | 1 => 0x1b4dbcedcc6911229d5f7be3097dc78321606
         | 2 => 0x1d606058528ee160f9f9091771703326135
         | 3 => 0x1b5fe0f60764b769cc689173ac598015a
         | 4 => 0x16d59302d0c15b24a247fa4dc7d18f2
         | 5 => 0x115b5e189e05cdc6420de9489924e
         | 6 => 0xc3a0e5c9c49bcaa73de8fcf6ab
         | 7 => 0x81ba949bb61a87b029ddd97d
         | 8 => 0x5208a9b42c1b6c25ef23aa
         | 9 => 0x31f5714fd76486b50807
         | 10 => 0x1d85b01bafe84a0bc6
         | 11 => 0x11062b5223bb7ddd
         | 12 => 0x99f073e0c85eb
         | 13 => 0x558c31dadde
         | 14 => 0x2ede81bd6
         | 15 => 0x195e1cc
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x29db89120de4773c48fe1e9b12351f667e3d139
         | 1 => 0x31efd5122d27e0ab5442c66fcfb0921269d21
         | 2 => 0x31d445567aa47acdf6df0405e798d1010e7
         | 3 => 0x2bd8859b4c72355b38990d07bc25f9984
         | 4 => 0x22f25817c81fbf56aaa7458ac94949b
         | 5 => 0x19a7f614aab4557dbf7aa717899b4
         | 6 => 0x119c5dd559177576cccaa25bb38
         | 7 => 0xb7484c4555f9eeab304f422c
         | 8 => 0x7238e9360e33d2bb87ed4e
         | 9 => 0x44c9a0d662cb65279a22
         | 10 => 0x284b60c51d072752a4
         | 11 => 0x17130eb717d86ea2
         | 12 => 0xcf793f7048fc1
         | 13 => 0x72c36d4b655
         | 14 => 0x3ea1e7c01
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x4e0c4d85614160acc5ff1577a43ee5a6e8fc667
         | 1 => 0x556684185a11202f0b4a46294d055fa39b124
         | 2 => 0x5028d77909da4513a336820d07e8c93a228
         | 3 => 0x434a694474f723fda101dff039d55445a
         | 4 => 0x33ab7d036c1ed99b729a3c10c14dac5
         | 5 => 0x24db2487c22add9950ed7788f7a70
         | 6 => 0x18c063a7d7a685a79ee213d77c9
         | 7 => 0xfd5bca54e325eb1659b1dd4d
         | 8 => 0x9be531a13aeea3dd404075
         | 9 => 0x5cf4d160e0b253776ce0
         | 10 => 0x3606659d3547933990
         | 11 => 0x1ebdd66b3e6d13b1
         | 12 => 0x112fb43eb8cc0e
         | 13 => 0x97739478beb
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x88b8e0b984161208f50ae6fef13e36111be6222
         | 1 => 0x8b67f9edd3c79ebc9928320c4bb362b9ee105
         | 2 => 0x7c4fa8fd71fd4b70d4afe3a02bdce9df7c2
         | 3 => 0x644867205355a3dc4f2ab22e7ea3fb851
         | 4 => 0x4a9d909ecd4d68d67f45ccf9e8d2740
         | 5 => 0x33ef0a3d2be5689e7b7f2f6f9a272
         | 6 => 0x2239cf0ae53aaccf9767542e2d6
         | 7 => 0x1594981b46d3f560102b99eb7
         | 8 => 0xd2129f54471cf0a3fb991d
         | 9 => 0x7c26063043625bd59050
         | 10 => 0x47a3b439a4513b5364
         | 11 => 0x288736dfa0a4cc80
         | 12 => 0x168c939f5f575c
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1037ece77751f3ac227a3368979d85cb11
         | 3 => 0x1cfcb5d066cd7606b777b711a22f017a6
         | 4 => 0x10c8b9f66498d56248553f49979d58d1
         | 5 => 0x5336f2cb6a1f7c156def4ec1185d28
         | 6 => 0x10e1e0b159e7275fe046adb70346b
         | 7 => 0x2855222d8c96dba29178ec1c895
         | 8 => 0x4e168bb084b67d42227e02854
         | 9 => 0x8294f21e412ce771ac1d46a
         | 10 => 0xc4892211b08c3467af410
         | 11 => 0x1119a002cd0ba0683516
         | 12 => 0x166f21096da30fdce3
         | 13 => 0x1c1abc891b774447
         | 14 => 0x21f148a82c9c84
         | 15 => 0x27ccf8db3060
         | 16 => 0x2d8e30d41d
         | 17 => 0x331b8332
         | 18 => 0x38613c
         | 19 => 0x3d51
         | 20 => 0x42
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x17ca4822707dc13e2662a798222267f6f9c088
         | 1 => 0x55bdbfb6152118f224c21b81766952c2cd1b4
         | 2 => 0x27813fe7bdae0138e0160a02b692e803b66a
         | 3 => 0x9519d42ddcec0f3bead571c87bbfd8a76d
         | 4 => 0x194120ac99c85c4de996e680c17d85b2b
         | 5 => 0x36fe672136ef90a47ae1d4cda448167
         | 6 => 0x659de0b77454f21ed6727863b568d
         | 7 => 0xa5d9dd5498a6be65b33a6d81d44
         | 8 => 0xf665c0a837c4ddab6b1565e96
         | 9 => 0x154a39d1003e049836eaf157
         | 10 => 0x1bd537b6842008418065a6
         | 11 => 0x22d155b8a1cd7f5cd7a3
         | 12 => 0x2a0bac535932faad7e
         | 13 => 0x3157214ac8bea38e
         | 14 => 0x388d7c28447140
         | 15 => 0x3f8f7ca56a69
         | 16 => 0x464465fea1
         | 17 => 0x4c994951
         | 18 => 0x52803c
         | 19 => 0x57f0
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x112ee8cebfb9eeebcd5246f505b87df6854b922a
         | 1 => 0x55a518506ae0db3f10a3890fce8745fb9d09ec
         | 2 => 0x10d542659c79253dca339d556f009999b91b8
         | 3 => 0x28332aeb00175b252b6d1838fdbffb5c7ff
         | 4 => 0x5025e60b3e6526ac30fe24f874dc6f89d
         | 5 => 0x8bff913bfdcffc7a711490806f20bbc
         | 6 => 0xdcbed3d65f9135b3a7479c6959181
         | 7 => 0x141212a63b379f14917a88dc1371
         | 8 => 0x1b648d3c85df47d14a204d081a
         | 9 => 0x2387bef7add7c74ad3c2d795
         | 10 => 0x2c3bf815b2e5f7459ded51
         | 11 => 0x3543f3b7691c4e61fc7f
         | 12 => 0x3e68873c9dbc6c1c7d
         | 13 => 0x477a4c0876ccf7d3
         | 14 => 0x5051fea45bd1f3
         | 15 => 0x58d0203032f0
         | 16 => 0x60dc38c016
         | 17 => 0x6863f52a
         | 18 => 0x6f5a42
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x6c70f35bb264f9576adbd1bff67e9a5e1279ceb1
         | 1 => 0x14c4ef6628edce49e35b95d3c8311309c14be99
         | 2 => 0x30a722e365b704952de952044ce424efa20dc
         | 3 => 0x5fb65f019afbfe677021b826a7f0b66bbfa
         | 4 => 0xa6190dc41d920338b8cb0f51467456dc1
         | 5 => 0x105a7898b94a5d638f62f10203c19dd4
         | 6 => 0x17da175fbbca8a466b532cf7f2f854
         | 7 => 0x20b2d34c1d9494b5d631a41acfd1
         | 8 => 0x2aa25039d51408233f06bc3675
         | 9 => 0x355d66e9d889623d219249b4
         | 10 => 0x4098f722112cc0b3c33460
         | 11 => 0x4c0f68e073f83b92177b
         | 12 => 0x57838ab8e7a43be6a1
         | 13 => 0x62c1a18f8f99666e
         | 14 => 0x6d9f5c0724c3f4
         | 15 => 0x77fb29bc913b
         | 16 => 0x81bb49e1cf
         | 17 => 0x8accc3bf
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x157b74a0cf7f4f7d952c1b4f9906fbaa356f3e830
         | 1 => 0x340d05647b806e9bfe8c8a67023cc8d8642a6b2
         | 2 => 0x6872cfdb6af6c2fc6ee5584de5a300f9ab2c5
         | 3 => 0xb7f5dcb89f382cc7312dd27b9f793426a80
         | 4 => 0x125c15da0c507b9f561ca36dd01c4a2c15
         | 5 => 0x1b21219a0b9c261562fd04ff3834f88e
         | 6 => 0x25a6b0f79077129b420877e9e5607e
         | 7 => 0x31a5fe8471529cb01b0924d9188e
         | 8 => 0x3ec7c03920c8d047fec63066b2
         | 9 => 0x4cb01c2f042baa1190edd7fc
         | 10 => 0x5b06e0476efa868b494678
         | 11 => 0x697c528b6089f02b606c
         | 12 => 0x77cb774d4b6a73ffc6
         | 13 => 0x85baaa30400fae2f
         | 14 => 0x931b37d69a322f
         | 15 => 0x9fc870ec1654
         | 16 => 0xaba683aa0e
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x335218dd9392d044ef0abddfaa8ddf8c7a24679cd
         | 1 => 0x6b9479337897088c258db99e31525b5d7af0795
         | 2 => 0xc31d538b7461fde454a8a9fb29dafb9bfb2e5
         | 3 => 0x13eb31bb94a3fe3401ea9af69db0827dcff3
         | 4 => 0x1e01c9f8152ea3f5a762cbb98b0fb134b5
         | 5 => 0x2a5be0787cfef7a373ca70eda6ff6ce6
         | 6 => 0x38b36613f004b5d28a6acd7d16fbec
         | 7 => 0x48a63ba812ae5279f4391b98637f
         | 8 => 0x59c5e0b274234f03c0de42cd98
         | 9 => 0x6ba36b3d21b313aeb260bb13
         | 10 => 0x7dd74b0e6770dae1adea2f
         | 11 => 0x90058d1099427767a297
         | 12 => 0xa1dfa0328c076522d6
         | 13 => 0xb32481e3a8e51318
         | 14 => 0xc39ffec229fbdb
         | 15 => 0xd3297c609df7
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x69823718413479e6e314d41e06dca679205e12151
         | 1 => 0xc7c8aa3ae3fcd8ed24f3587994d4e74d6f9b681
         | 2 => 0x1508cb90ff46f74710b148f16efd8492be5e93
         | 3 => 0x2078996828ea14a94142f77977f1eacf3f02
         | 4 => 0x2ecad82bc8c7054c53bc28493d19ea024d
         | 5 => 0x3fc2e914fa655cb51b7c2954e215c6ee
         | 6 => 0x52f840d3f57ab8724351fe967d8711
         | 7 => 0x67e9a753d97c818a4438ebde9193
         | 8 => 0x7e0defe83eedf2afec503199ad
         | 9 => 0x94dff8245714ad7ec0023291
         | 10 => 0xabe6093020b92b2ac4e227
         | 11 => 0xc2b59cb08815c33758ee
         | 12 => 0xd8f4a5c33471456530
         | 13 => 0xee594e40307ca958
         | 14 => 0x102a8d659c20118
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xc5a2927b3df99ecf2bf094104354c72da8cbc7892
         | 1 => 0x15a83a26c36073bfbd99d2a416f0928fa644e9c0
         | 2 => 0x227217d1800edc358b1ee2982d0d250bec3a6e
         | 3 => 0x32d917eca4002943b6c453721252aa7b5b0f
         | 4 => 0x46b61d615546dd45066ff7d1543ae46861
         | 5 => 0x5da2c1d3042318ba80e880a98d59b9fe
         | 6 => 0x770e2dd8e3bba56628426cab5fb129
         | 7 => 0x9252fb14d748aa906cf84a9fc964
         | 8 => 0xaec8d64f8baad3967b6c172a10
         | 9 => 0xcbd083a41ad17926f84e6464
         | 10 => 0xe8dae246423f2f9a78ea78
         | 11 => 0x1056c32b9148bde7fb802
         | 12 => 0x1211cdd455850c73885
         | 13 => 0x13b98b45f976ef6f4
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x15b5f07780c7e4703e41d426961503cade475d8118
         | 1 => 0x23d01be4cda8b304f219ec4d2252efa469e86e77
         | 2 => 0x365edb8ecdaa88c0811e1e8c11b1d1d996b8e1
         | 3 => 0x4d5dcdb0c8e4d575e613bd7ada134230bba6
         | 4 => 0x6875b6aaf3293046ca523880b34eb84415
         | 5 => 0x870dc927ebee82d36886a85cbff7f128
         | 6 => 0xa86578f6e074414719a84722635192
         | 7 => 0xcbacc840940f14645cf240b9d794
         | 8 => 0xf016bca62d492a02614936e6cb
         | 9 => 0x114e560372ed46ad2e90e66ac
         | 10 => 0x139705fe6fd3de3b6c025c7
         | 11 => 0x15d27c705d773d2bba6da
         | 12 => 0x17f9432b342fe5d9406
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2a0003e15f2ca1995ed85778ea93639c0ee0
         | 3 => 0x4b279bdb0cce177b47fba4bdceb3c91048b
         | 4 => 0x2b8ab9271f3a3a8c3192177fbe5117b30d
         | 5 => 0xd7f6e7a9663884153835b42dd2c6f60a
         | 6 => 0x2bd45fcaa8ad7d97edada565f2f4ea1
         | 7 => 0x68be057e7c07c2f0ddd4972101246
         | 8 => 0xcad7f47c46bdb6c3851d4ab08f5
         | 9 => 0x153466f32644bc84e45707066a
         | 10 => 0x1feba5c2bed780e4a28ab8e9
         | 11 => 0x2c71b63729c96a857f92f5
         | 12 => 0x3a50c998b32534546520
         | 13 => 0x49106491f1069bad53
         | 14 => 0x584045d2a94a79ca
         | 15 => 0x677e16395452b3
         | 16 => 0x767790b8ac1c
         | 17 => 0x84ea8192e8
         | 18 => 0x92a396aa
         | 19 => 0x9f7ca4
         | 20 => 0xab5b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3da45d45f2668b836bc9fa862a68b77da70cf21b
         | 1 => 0xde3a50d6eefc0f8e78cdc8c7c42896fdf6fe0ce
         | 2 => 0x6678fde6e7a66c572072bedb7c393e2ed66f1c
         | 3 => 0x182ed9755261c21842b700b7af4a1e7a20406
         | 4 => 0x418ef75d0269a9aa3c2c2d3262efb90c491
         | 5 => 0x8ecc6bab2af5a3f7b5e0a4b64dc48b66e
         | 6 => 0x107ec962eb6240ee835b843d4c14fe87
         | 7 => 0x1aed8dad205b6b55d6a6dabea995e9
         | 8 => 0x2803537d4ed1db376b17163d377c
         | 9 => 0x3753777c7c413e9c50c6e78b9f
         | 10 => 0x4856ea3e71256976ade2ddc9
         | 11 => 0x5a815247f0773bbb0ac148
         | 12 => 0x6d4e51ccdb5d0dc3de5e
         | 13 => 0x804894f29d30390941
         | 14 => 0x930ca5147f3be859
         | 15 => 0xa5492680e1ca6a
         | 16 => 0xb6bdaba153d1
         | 17 => 0xc738de7532
         | 18 => 0xd69673df
         | 19 => 0xe4bd29
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x2c8a354001fab994af16b9f74e53c482545e99634b
         | 1 => 0xde278583dbc36884c9c5d46ff420624fd0da2b0d
         | 2 => 0x2baeb1a35bdc6497712dac427196c568b47d65f
         | 3 => 0x685aba539c10a22f133da9cdff31f4b055472
         | 4 => 0xd01c65bce21d19c253bbceaa2bfee58d11d
         | 5 => 0x16b99a3a40268fcd0cf59edf37b2f22299
         | 6 => 0x23d6e0f3f7c1caa2d194c5f5bd93455b
         | 7 => 0x34258c2efcf965cb6c1f9b09a50e4c
         | 8 => 0x472ea7d80404eb0d3636ef240119
         | 9 => 0x5c57608e57c4bf403b6b7f285a
         | 10 => 0x72fa34b5ad82f6b60e709036
         | 11 => 0x8a77d6a26be43a0d1443da
         | 12 => 0xa240c713b405067dcee8
         | 13 => 0xb9d9ad8b03322d16d3
         | 14 => 0xd0dc5401a35b6d38
         | 15 => 0xe6f6b4502ecfbf
         | 16 => 0xfbe90d6f095f
         | 17 => 0x10f8398e194
         | 18 => 0x121a437a7
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1193ed0b979391480b1c5fb9a0fb3f894b50de9b438
         | 1 => 0x35e44db9d74e4585c2795b4d3fd68adb5793e6c8b
         | 2 => 0x7e498a07526a2274899bf587886100d45eb0eb9
         | 3 => 0xf881d69e79538aed23362b73501e9bc1a9482
         | 4 => 0x1af5b2cdd37a62a309e03f83bb0fc35efde2
         | 5 => 0x2a7a79f63bf4843c5550a3deb75a36ea8a
         | 6 => 0x3df79c5d9e05105fe5cab1952e517d74
         | 7 => 0x54f6e823fdd0b5e0e027af7b4ea55f
         | 8 => 0x6ecc1684460bf607e808b19799ea
         | 9 => 0x8ab3e4cf106ddbf4f7cdca2e6d
         | 10 => 0xa7eb0714a683650a014603e2
         | 11 => 0xc5bc7e502f9b46f794be09
         | 12 => 0xe38914489fb7c4cf9f94
         | 13 => 0x100ca23b77dbb2e502b
         | 14 => 0x11d117c0a8ca5bde6
         | 15 => 0x13807add6ff8f62
         | 16 => 0x151699976b1c9
         | 17 => 0x16905c364c8
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x37bbbf4e4b71ac56e64059909d92cefdf026022562e
         | 1 => 0x8717757fe9364acfd9ce3a23d40d0e92222724176
         | 2 => 0x10f29b2d348fa2d16b3c00897cc4229741ad2efb
         | 3 => 0x1ddb41f97e7e989e15263b84fbcc9a738ef61c
         | 4 => 0x2fafa19ac7b60e4e9e3cd4957c532eaf9846
         | 5 => 0x467a17e9901ed44006078059756534347d
         | 6 => 0x61d39b567391c9dffce739bdacd3bd68
         | 7 => 0x810489ee2a359011940b315cb567af
         | 8 => 0xa32a2b5b2b8b96d1962a45e1e767
         | 9 => 0xc755c7804f70e1b26d304945fb
         | 10 => 0xeca20a00bf10a50dadef6c8b
         | 11 => 0x1123f8e19cb970a42a76134
         | 12 => 0x1377acf77be9f939cc70d
         | 13 => 0x15bbdbe20d1f37ba37a
         | 14 => 0x17e8eb90c88b732f2
         | 15 => 0x19f8e295be8c585
         | 16 => 0x1be7386f2a175
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x852d74f4313be26824787233f0bc4e337e46fb6f7cc
         | 1 => 0x11742900865c668b2fb05339494c801e0cbfc83234
         | 2 => 0x1fa9e038649e64e7c6d00ee446bdd05e1e3f966f
         | 3 => 0x33bb0dcef4206cf32f82f9e70c5dddb53d8256
         | 4 => 0x4df225fc35bd7253a6a9a1e4b26724bed317
         | 5 => 0x6e0cd3cd80ef8cdc297815bb540d0d0afd
         | 6 => 0x935574128e200111a6b43f3e6ce657f9
         | 7 => 0xbccd46b3e5d084ac735d98556521c5
         | 8 => 0xe9552f9293d247984b400e460ff3
         | 9 => 0x117ccd8ea9e780375168f21f4e9
         | 10 => 0x14726ea54cb2246ca910601c0
         | 11 => 0x176742780fae6571dd126d5
         | 12 => 0x1a4e811cc76267f0cd0a5
         | 13 => 0x1d1d9626e831c7bcf8e
         | 14 => 0x1fcc01deab8a802c1
         | 15 => 0x2253270ec4f17da
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x111d8cdaf4da012fe597e932a83a691dfeb46c8ffdfe
         | 1 => 0x206aebd92e330b4f90f823ba2a89c356b39c0ec640
         | 2 => 0x369f660f4220e66805ba813123ceb0ac1d5cbd45
         | 3 => 0x5456d10f54f60afcedd7683e8a4a375f4441e7
         | 4 => 0x798efe50d37eff7c3a2b055691ff82654eb1
         | 5 => 0xa5aaff729866f775db274f11c85a5cd255
         | 6 => 0xd79b8ec8ab3ce84c502656875b0de290
         | 7 => 0x10e110c98ee0e447fea364fd358569c
         | 8 => 0x147a6f6d7ede5732e1018e790d7b8
         | 9 => 0x1830320dc9aa181ebeb30e75ed1
         | 10 => 0x1bee8ee39437b3b48c572686c
         | 11 => 0x1fa432a0379feb5f9f9daf2
         | 12 => 0x2342767326a2127fceb3e
         | 13 => 0x26bd55a271f8ab80e55
         | 14 => 0x2a0b3f0195f1b1962
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2010a621fd05e286452830ebbf06f33f6dee5402a7e6
         | 1 => 0x383bde5af4970b3ab3742bf5cd3392c583ba357a76
         | 2 => 0x597593aa913831a91e4c8c620dcdbca94e8bc402
         | 3 => 0x841544c3fd4375b133e3cf1bf2f0434caa5656
         | 4 => 0xb7b619cb3755920d51a535ea60a9deb73948
         | 5 => 0xf34e9719603afe2c7ca5a8fed989106a00
         | 6 => 0x13566b3996c13dc58126b2a1e3120d082
         | 7 => 0x17c50b3f96091b819bc9b54d724ad4a
         | 8 => 0x1c65707131317efd92cd23e76285f
         | 9 => 0x211db8edce493872efcdccf57d7
         | 10 => 0x25d69ea59f64089adb353cbc4
         | 11 => 0x2a7c005091c4b8ff17804f1
         | 12 => 0x2efd024e9871f36cc3649
         | 13 => 0x334bf0536bcfcc4daba
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x385dcfa1bdef21f80c6a5cf600e60761dd56121cb513
         | 1 => 0x5d002d2ecc57e73064012434b1f44b82c50bc0eaf0
         | 2 => 0x8d3861ebfbce444e6ae960008808f590fe2065c2
         | 3 => 0xc8fc13f6e9e100a99e37253bb25bf5e0627b19
         | 4 => 0x10f6973a60274b7e742603f8fec6b927d6ade
         | 5 => 0x15ef4087d0f07bd2c1b570ecac6eb11bfb1
         | 6 => 0x1b5a7bd3c45a545ae2060043ddf63df24
         | 7 => 0x211680a0adcc1daa9967e9817979e1b
         | 8 => 0x2701ffa314554c5fff4c1bee24a18
         | 9 => 0x2cfe1703ef028d9e49fbe837472
         | 10 => 0x32ef66b0f994211d6a8f29ff2
         | 11 => 0x38be82e3244532ca280c6d7
         | 12 => 0x3e57fd2ce73ca79569456
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x6d745afc1f76f113c8c086d639219375fccadd
         | 3 => 0xc3def8270dbf3d51feb8d822138f95205bff1
         | 4 => 0x717c148519b3b94b0199c966c59eb3634110
         | 5 => 0x232e3f9146a3d853f74ead28147cd4a0c6d
         | 6 => 0x723d889c069b018900ae765e9e0058270
         | 7 => 0x1110360ecce9bc60b3a753754453dd35
         | 8 => 0x210b9f7d2d8497e9a91c5efa9c76f4
         | 9 => 0x3745bfc5004e5b44b0852e4607c5
         | 10 => 0x5334a027a5e1835e99e10839db
         | 11 => 0x73da127e9ce4477beb323fa4
         | 12 => 0x98030352882607c37620f8
         | 13 => 0xbe756318dea97c91e40a
         | 14 => 0xe60c917c203d996003
         | 15 => 0x10dc8320904863669
         | 16 => 0x134d1cb8db5ce35
         | 17 => 0x15a7cc6a81086
         | 18 => 0x17e43568923
         | 19 => 0x19fc1f35e
         | 20 => 0x1beb267
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xa0a5fb8a79a92803a419992e55d58d7cb80353bfda
         | 1 => 0x2432ac32034b98c67bde90ebf02926c6bb25f17759
         | 2 => 0x10b136471823a1cc49cf3318a3fa0cdeba2b65f70
         | 3 => 0x3f07c47c2eee464ae58638cfb174b2e741958bd
         | 4 => 0xaadff14cb95a50d57d776bc05c97e9520dc72
         | 5 => 0x174344a8fa24e4031a19ccf9a41adedce871
         | 6 => 0x2afee1e763522f8b92c6f87066d6e50a1b
         | 7 => 0x4630a257833c4bf8052aabef9ce450e1
         | 8 => 0x684c788d22ac399b6cd3a036341a9e
         | 9 => 0x90373f7b6578d970de3276153030
         | 10 => 0xbc90ed2827686d4b665184ccdf
         | 11 => 0xebeba986720706871e7aeb71
         | 12 => 0x11cee686365d312aea87bce
         | 13 => 0x14e674eda483156ad1fe3
         | 14 => 0x17f531198c355325974
         | 15 => 0x1aedd96864e509b22
         | 16 => 0x1dc5ee51399d3f5
         | 17 => 0x207565c1308c2
         | 18 => 0x22f655a3706
         | 19 => 0x2544a0017
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x74146b4df471a5765608a58cdf1c4e7e97be00bfccb2
         | 1 => 0x24300ef38f696b7bc7d9c3de61d3e02e717f8e4c524
         | 2 => 0x71da6e9df92456d57e7db427854e56eda8848576e
         | 3 => 0x10ffe81fb5572ef41f29ad3f694c36afd788bc01
         | 4 => 0x21e70b6c8f77613909e3e9c2c05d1413f42090
         | 5 => 0x3b3bcf18d1d2c2bc1be97a05b94312b9e154
         | 6 => 0x5d6b095edbcfc81e5dccfeb510fc01941c
         | 7 => 0x87ed1a47f567417ef96a98395447f022
         | 8 => 0xb98bfc037378338c533bde57810b15
         | 9 => 0xf0b42101aa159dcc989483719279
         | 10 => 0x12bb61f00f3ee0cd23a7f38d326
         | 11 => 0x168f2b2b4bd979063f9723c86
         | 12 => 0x1a6f3c984f479b82c4e71ce
         | 13 => 0x1e477d639bcad2483d2a8
         | 14 => 0x220746204d17d7d3e82
         | 15 => 0x25a1394ce5651ec90
         | 16 => 0x290af3671aaa6bf
         | 17 => 0x2c3cab602271d
         | 18 => 0x2f30d1ad68b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2dd01baacb561b14f2af8d02758e29fbf23bfb08b6cea
         | 1 => 0x8c764747753c315e06c142c29ef983d55bfa63eb9be
         | 2 => 0x14928bd239d0762c4780ec5c81ed92a9f5b10016e3
         | 3 => 0x287bac98587c8e3a672d69f5a64ba56745d4ea56
         | 4 => 0x464575983dffd1862e758247d0ca553b4d0349
         | 5 => 0x6eb90897ae92acbf9aae3d376e86a61a23c8
         | 6 => 0xa18618810794a3ec8a00497ba8916c0f08
         | 7 => 0xdd789e3c7b6aa90d7654e974cbde445b
         | 8 => 0x120cf931b66e006a59170a07b84e9ef
         | 9 => 0x1698e004c8a0a2b29f1dd11c47ba6
         | 10 => 0x1b5b6d1365b9c06b69a1e87cb7a
         | 11 => 0x2037233dba80254521f1fa29c
         | 12 => 0x251211c5cdfba4b291a81a2
         | 13 => 0x29d648684d10832f5c6a9
         | 14 => 0x2e71d2d14f3fb236d2f
         | 15 => 0x32d671b17696166f7
         | 16 => 0x36f934e22cd942d
         | 17 => 0x3ad20c09bb775
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x9142ac685ebc41b5a57867d31262aaa94a8ac9d73595b
         | 1 => 0x1601ab5b36f0d64b76e47423af96d4b1de1815cbb2d2
         | 2 => 0x2c2c6c2eef4e8d78d8229cf0aaa0f9d7aa11317ff3
         | 3 => 0x4dd23a4efa9eea6bfdef387f670e64eef78cbe10
         | 4 => 0x7c4bcd64e7e5caeda63e0695a9cf89fb20d250
         | 5 => 0xb7b444c967328f1f0ed5d06a9b3d719e8024
         | 6 => 0xfeff21efc11ebf0d6386d056954a279d2a
         | 7 => 0x1504dc9cf5c6904cd48860ef3ecc33679
         | 8 => 0x1a95148c7fea1bd87174868e5ce3961
         | 9 => 0x2079b5cabb416553b2fb3e0d7d4da
         | 10 => 0x268d6372beaea7f91b27f618c66
         | 11 => 0x2cae533d399feb5813c635872
         | 12 => 0x32bf455e9c476c8b91eb6c8
         | 13 => 0x38a7c66989825ff8b2806
         | 14 => 0x3e5404c782a74b200c1
         | 15 => 0x43b46cee7adf09eef
         | 16 => 0x48bd2d08df2c9bb
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x15b1cb8514eb412b0aabb27396388c8d0a1a8e04f2aed7
         | 1 => 0x2d7e0167b7e02b169a12573936db2da0c9ea6e36fca6
         | 2 => 0x5287e4ba96178c407e8048dbba56c23989414747ff
         | 3 => 0x86d674d9ad992b560294f6247162158b929021b9
         | 4 => 0xcb2be3481dcf6988463a680fbc5c13db0309dc
         | 5 => 0x11edb6601dbd64618cfb3bb191a2fde749156
         | 6 => 0x1800b9ce67a8636ae3613ffaecfe1a20423
         | 7 => 0x1ec248a0bb0e679c18285a27b97aa1933
         | 8 => 0x26039cc5c4d7ef0e738507dec962be4
         | 9 => 0x2d95bc909fcfed2117bedf6d90676
         | 10 => 0x354cc5f0f4986263139ca127899
         | 11 => 0x3d01be5ad31eb458336e7afcc
         | 12 => 0x449354096459420d069e9fc
         | 13 => 0x4be5f1fc23f48c7db26f8
         | 14 => 0x52e36fc800ef5c61652
         | 15 => 0x597a8ec9e163bf367
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x2c9c28938e33311911ab0db9418aa1a9de062ced1405ca
         | 1 => 0x547ee4566e47c5bdd61f319b6422f064bc0df9b39a20
         | 2 => 0x8e5fed7ecd3af3fc1c665c9f6df06f38c5fce3fc01
         | 3 => 0xdbd59c26087a60ebf09bb45d0962c9a1c562c18a
         | 4 => 0x13cda64f34e86ef712475cb683d970157583265
         | 5 => 0x1afd55774d925e1eb986de476bf0efcd34dcd
         | 6 => 0x232036d94cc549665600fa08dcb62f76312
         | 7 => 0x2bff9d782125c3ee4b86d30113ba9ed72
         | 8 => 0x356174a7faf5cdb5169db7182f6b37f
         | 9 => 0x3f0d56294c86cb3fc811b8ea77eeb
         | 10 => 0x48cfac53602231c2283790ec024
         | 11 => 0x527b4ca7ff31b2150728321e9
         | 12 => 0x5bea04c3f769d9beb04ec1f
         | 13 => 0x64fc7f57b35937f227eb4
         | 14 => 0x6d99caea53b5cba7b68
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x53936aba33bfb704874a8cc4bc941157af6ece832ce176
         | 1 => 0x9292bf6541f0a24599d8f883b6d8e29c18d221be42f2
         | 2 => 0xe92dc2510530c3bddcebd52540d428e2bd0893e738
         | 3 => 0x15848b1fadcd4e710763d2b01b9976b1d5a92fd86
         | 4 => 0x1dedcdbbcd89aa49ad088d9c8121b51c192128e
         | 5 => 0x27a365be318bfaf9b1da444a02e5f21a887d2
         | 6 => 0x3268115d2678c190dc112981146e25931be
         | 7 => 0x3df5ce761d290e2ce1007cc22a900de63
         | 8 => 0x4a055359fe16fd8fd71787f4de4e57b
         | 9 => 0x565327c2263d63f6e463541c60e74
         | 10 => 0x62a29fc2fd6e06053e8b6d5c345
         | 11 => 0x6ebf40fb1de579ecdc1a05cee
         | 12 => 0x7a7d186784e22d06bd005db
         | 13 => 0x85b86b6e17eb6465b7a44
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x92eae9f00de3efda8cafad849ac8db8c7d68e93f73530b
         | 1 => 0xf268628135c5217ccff36617ecd939df7686eaf208e9
         | 2 => 0x17019206af0c3cbca364113d4c54fecff0590dbcbfa
         | 3 => 0x20be25e8ae42aebe4dcc5730e2b9ec75dae7b7d9c
         | 4 => 0x2c377af95d102a08da930aabe787ba1c6e594b6
         | 5 => 0x392cfbfc6d3b44e6f59d5fb05c5d88a0f8d73
         | 6 => 0x474d31611335b5d5df45bf8dc50010f62dc
         | 7 => 0x56400ba52425a989adc24e010a6e1654e
         | 8 => 0x65aeb6562c368c9b0c62fdfb0bd2f53
         | 9 => 0x7548b04a2dd5178b9b0e4299b0dd1
         | 10 => 0x84c69c184e06275d579cec0ca84
         | 11 => 0x93eb6acf675859a73c25010f3
         | 12 => 0xa28473b65ecca7244377a6a
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x11d5aa3e5b6b4154cec2d66951d26e1924e71f2a2
         | 3 => 0x1fea8be0f4da39a931c2478cbfec797683c39875
         | 4 => 0x127dfabaffb334e7dd0cc6d0abee42ec7d9047e
         | 5 => 0x5bb9320fb24062970920e889ba475fc86c494
         | 6 => 0x129da66665bae4ddfcdc97d6d2bb85014d7b
         | 7 => 0x2c7d244d68378e1cec426ebc158f46390a
         | 8 => 0x5628bc654fa81664c34355cd080d0491
         | 9 => 0x901cabba8dd95cd909c004007792a7
         | 10 => 0xd8f121750fa88a9518bb0e5f61d4
         | 11 => 0x12e0f42155b3417e6fd7834b8d8
         | 12 => 0x18c5646fc57ef7818e053122b
         | 13 => 0x1f09337b125d142aedcb9d7
         | 14 => 0x257cb058c932212c08628
         | 15 => 0x2bf6137d799102cff61
         | 16 => 0x3252694869f7cdcf7
         | 17 => 0x387591ba35ba437
         | 18 => 0x3e49bf72d1024
         | 19 => 0x43bebafb03e
         | 20 => 0x48c91420c
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1a2d213662596266a117f26df0240f3159c5975a3d53b
         | 1 => 0x5e5f29e4f69de69575b417798454be9759c4e418f264
         | 2 => 0x2b84eece3dc7c16429d6e8ff642a8288dea645c2862
         | 3 => 0xa4553975fe55a8ac23d0869e4268e076a6620eea4
         | 4 => 0x1bd82e8cc70435f6c692b2de6fc5487b262a56fb
         | 5 => 0x3ca6f7b0025a2543a81c5d3754d1866d5123af
         | 6 => 0x701a14866e05095b54e0603ed49c1a4aa528
         | 7 => 0xb7018e041fb44a5a129409470b336e397b
         | 8 => 0x10ff025af1bde1f6f2924d174f016daf9
         | 9 => 0x178037a51b3eb9422e65058c3570673
         | 10 => 0x1eba5848e0b03ee62555ea4ff12c4
         | 11 => 0x2671c3fefdfa9baf28a9b76ac09
         | 12 => 0x2e6e3e6a97dffa2b70e835f66
         | 13 => 0x367deeada3c3265896f86be
         | 14 => 0x3e7692d53ca97f53783e6
         | 15 => 0x46359a2c1e71a1da400
         | 16 => 0x4d9fa57737dd314ef
         | 17 => 0x549fbf13e2bc3a8
         | 18 => 0x5b267c0c6005e
         | 19 => 0x61292155e28
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x12ea1e1900ac80b38a8a4b49500ba795a95d3b998fc45b0
         | 1 => 0x5e58da91bbd590a1a6bf32d1883c1ce09ffd5ac608baf
         | 2 => 0x128d69e55b7e8d48dbe01d48f405537b9132df43c3f3
         | 3 => 0x2c52743d6e62ac59891674928e0403af4a8f005c54
         | 4 => 0x58648f7f06a32389573f934948afb4dec74db63b
         | 5 => 0x9a70558d9c9a2d2d1c25fb446e7421e031cf3f
         | 6 => 0xf391883744b10340888e6a5cc7137b7bb0b4
         | 7 => 0x1626673d95614711f7047534cefa61c5c2a
         | 8 => 0x1e3c69f6fe8ce622a98f081f9c70e8ed0
         | 9 => 0x27395acd065345172729d53e982cd12
         | 10 => 0x30d6e980c1dabc2613c590d470e70
         | 11 => 0x3ad167f880545ba122ba8894f97
         | 12 => 0x44ebdefa066d3c3a664de5d1d
         | 13 => 0x4ef1e6f0c48af6cd57bfeea
         | 14 => 0x58b8130038342771c0f39
         | 15 => 0x621b8a06b225ea867a2
         | 16 => 0x6b013627babf2a417
         | 17 => 0x7354cb97ef62122
         | 18 => 0x7b07cbc9ce346
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x7770e5d3f1c11ec327d10807f7188fe8a558fc51029d619
         | 1 => 0x16e361bc8cc438cd6b46a7679437bb1ce6ed7f68bdec1f
         | 2 => 0x35a316bea85496ebd389ea6661a030bc2b8fc9f2c137
         | 3 => 0x698cc2d3d4ce32b7c2992924d7708f67b1d273e1fe
         | 4 => 0xb73781b21f9d36250a1b587028119518bbb63e48
         | 5 => 0x120afbb98db5e997d3630e7c4cf56ea66db0645
         | 6 => 0x1a523fdd5b07ee4a7b366c18f378aa9890236
         | 7 => 0x2417101307a6a178399689be8001c720d80
         | 8 => 0x2f103d0b9484b90a7d51b8f7465858723
         | 9 => 0x3aead2c1d5be8b194bb41681df499ef
         | 10 => 0x4753d88bbb65c87119d6b5889d42a
         | 11 => 0x53fe68abad8583d3c478c838173
         | 12 => 0x60a6de8ab70bfa6de90bb959d
         | 13 => 0x6d1405798cca469423eef15
         | 14 => 0x79170cd0a337e622b6b6e
         | 15 => 0x848acef5cb31152cce4
         | 16 => 0x8f52c7afdbc89108e
         | 17 => 0x9959f1b34fe0ec2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x17ab841eaa78dad61f47696bb1619450ab4fb6937292aaa1
         | 1 => 0x39603110479bd6eb91fb30608979d3d9ac61f5ca874674
         | 2 => 0x732bd8fac3f60451def5fff8cb4dc5a3fff2390ef8c7
         | 3 => 0xcae69ec53ff11f211aea3035d5f3073e98230adced
         | 4 => 0x144134d8056b6fa8bdc668a8f6d665f333361ab0b
         | 5 => 0x1def88c05c30e9c60d8947ebacf894010545329
         | 6 => 0x298da26b565299b75c3a6f8867a0754e768cf
         | 7 => 0x36cd803634fcad084bfd0d268f819900bb4
         | 8 => 0x454ed11df51d7ff9ea7376c0127744ddd
         | 9 => 0x54ac2a138a9c60101dc10b016690087
         | 10 => 0x64841c96bd836f2d3dda670b537db
         | 11 => 0x747e8b9d2d3f2e9bb94b18c0250
         | 12 => 0x844f31fae6f2080f8e6757084
         | 13 => 0x93b64e2f574b7e0ef1635db
         | 14 => 0xa2803373ae006184902bf
         | 15 => 0xb08445716b13e3092c5
         | 16 => 0xbda3b3efb39656ba2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x388fdce0ceae1a0aec202e6b8270eaed16680ff99dd67b57
         | 1 => 0x769bdd88ffeac9eb7539ac303ebc69d3a2c2da0a9730cb
         | 2 => 0xd72dea2c3cb2d37ce178770ca790b3824831d28ce363
         | 3 => 0x15f8f3c504dd0dc14067ec50fcdccc61d1c2b6aab44
         | 4 => 0x211ba1a52ee7c79e54adb379e5f322f6b24b3808f
         | 5 => 0x2ebebdb39950f56f8f9763fa717a3802105f5d1
         | 6 => 0x3e9520403d3e13498f89ad9c05367b81cb0d7
         | 7 => 0x50329090090ec53d5d3bccc461bf95cc3a4
         | 8 => 0x631d15207418f2d1f1d381e3d461f5f13
         | 9 => 0x76da2e2747c9e8669ae94599e343ea1
         | 10 => 0x8af76c97d05eb7f224e2025752b3a
         | 11 => 0x9f0f2bf5a46b8f1b2883f79bdc7
         | 12 => 0xb2ca8a531fff281a7c96bbc29
         | 13 => 0xc5e19c6ae60fedcca82604c
         | 14 => 0xd81a9c77ebabb4e33e70a
         | 15 => 0xe94895082585877c0f9
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x744edfee3495d590cd527a4b595bc1faaee17660482e1583
         | 1 => 0xdc4d1e8588bef00bf32fd217cfa7341438949deaf121e8
         | 2 => 0x173359a44a3ba75d44aac35b5fa8a98fb2e71e5323d8f
         | 3 => 0x23d2bc6d7c230f21b29b70824d99b18e6b42eeb225f
         | 4 => 0x33a210de7d4f6bbd9cefc26fa1934df0a5788208b
         | 5 => 0x465eaf458c99416782765f5d46193df368a694c
         | 6 => 0x5b955b2254623f00c3a5a7c8770c76978434a
         | 7 => 0x72b77f6d53e61c8b93e9af3ea25ce879d6f
         | 8 => 0x8b2da64b418c700563cd665e31415a870
         | 9 => 0xa464bcc1d42b8d3a978fc763fa544d5
         | 10 => 0xbdd63eb131def045a13df342cfb35
         | 11 => 0xd70c6592e962efee21ae12b78bb
         | 12 => 0xefa39802f7db20b142cbf3702
         | 13 => 0x1074a2336de2d8685af507db
         | 14 => 0x11dbefebff4e6a9174cbcc
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xd9e6e9b153979c4768721dc469eb7f65015e0a61a4f597d9
         | 1 => 0x17e27942c293f592a4b5b57e6f99389b84dc0f99cf74ed8
         | 2 => 0x25ff63d07d1ce83062bd919d4345ba57b9d68a032b5f1
         | 3 => 0x381a5e562fffea2eb0704c3908b164f4e4b11c319a5
         | 4 => 0x4e0895e6f43e19dfc39d676fb899c3d9fd23c34df
         | 5 => 0x675944e49d254519d3ad9d5b0da3a679d7d1f7f
         | 6 => 0x836cac5f5764e2415b11955a367cdedbebf99
         | 7 => 0xa18c3b7d64cec166e2b8c38ef20a8b5fa79
         | 8 => 0xc0fe0bb192e3f17ec461ffba7236e831a
         | 9 => 0xe1122be75020fef30b210113670344b
         | 10 => 0x1012a66366dd4fe35ae71d5c81e784
         | 11 => 0x120bde361aac63e8194b2440f29d
         | 12 => 0x13f5a0aa1fa5aa9ccdf924d950
         | 13 => 0x15ca1b3aa4668555a10cbf96
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x17f0d099b476677789f85683cfcfd52d393c99fefd5596f09
         | 1 => 0x27805bd438718a1b3b619be4cf59f8dfdc16f779f512f1a
         | 2 => 0x3bfbc89720a81d016c2cea6747c8f3493de18237aa04c
         | 3 => 0x555eb67fcc26b216fafef9c677f99478325e9e8d47c
         | 4 => 0x73493bbb2fccc656bb191f5c9d521cd6bbfad8437
         | 5 => 0x9512ec5535f4328d7c0a9a92731e25361996445
         | 6 => 0xb9e75554e568484c687f36c22f0e9c6af7f3a
         | 7 => 0xe0e0d28a652d619605267543fb8c5704e31
         | 8 => 0x1091cf611008a175a5a2439e1e8e19191e
         | 9 => 0x131c9d19543d1d47c5a0aad406f7ec09
         | 10 => 0x15a2d4d41c2b8bab621f7e90e7b1d1
         | 11 => 0x181a832bc66bc215dc9398afb87d
         | 12 => 0x1a7b66b069c8939f381362877c
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2e7a48c2b8e83c18df11b8722d9bfe9d749bd9feca2
         | 3 => 0x533770e964f371c6c5d8879cf61dc32496493e1ed6
         | 4 => 0x3037ea2deca75c073231f1cb4dcef2be2b36086ed
         | 5 => 0xef23d2f6c97ab998971c240fe655f41ab52d0db
         | 6 => 0x3086332ef19393ae251c08607848b0b8d4dcfe
         | 7 => 0x73ee2847e2b91b67d2f0bf67cf718251dd97
         | 8 => 0xe0703a31d94ee348f9ca84b98ff7b2a50c
         | 9 => 0x1774369c20ebfaaa6487d0cdb63a44cfe
         | 10 => 0x234b25907dec93ff52f510b54e48b2c
         | 11 => 0x311f4f3d73c7f57f2e77a17b5987f
         | 12 => 0x406df784f0fe4668e0e2e430577
         | 13 => 0x50b1a57284e564dbaa0fa745b
         | 14 => 0x616e2c2b9e54f18d6a1f38b
         | 15 => 0x7236ebe22fd7fe7e1a77d
         | 16 => 0x82b129be984f2974711
         | 17 => 0x9294054e2cd42deb7
         | 18 => 0xa1a72066be3319f
         | 19 => 0xafc0ad506179d
         | 20 => 0xbcc34fd8e46
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x4437f4702d33f1460bdb090bdf38037f83ed3ce973b6d88
         | 1 => 0xf6067e6cbf0b6b74705077a67fc55871b5448b3b5ab0b1
         | 2 => 0x717a7e41b57da83ace01bf6151281092a784f51dcee56
         | 3 => 0x1ac7650b0f95ac75d1eca60ba7093c0ca856d6ad0760
         | 4 => 0x4895999390c315daf03b172e8b45c30b00b1cf2535
         | 5 => 0x9e11a376fb2195aeb2d6b666cece81f6cc9b032e
         | 6 => 0x1241280bb49da651945a6d9530e19c0b3b74a17
         | 7 => 0x1dca8ab0712d0a81c2f3c8fb53b04110f63a1
         | 8 => 0x2c40ea3577580f5c458fd47b09497248bc4
         | 9 => 0x3d2b4ffa793214c72cf46137c8b2a53b9
         | 10 => 0x4ff3be389b30d3b5c73e1e30a371f59
         | 11 => 0x63fe99ba69b9705a233209e9410ea
         | 12 => 0x78b9560d44446717ab2a3671ee6
         | 13 => 0x8da23b33eef316f358c2877b6
         | 14 => 0xa24b7b33c9a626b54cf23a2
         | 15 => 0xb65b6bf1f6d8c688ab6ba
         | 16 => 0xc98b3126e2caeb0fcd9
         | 17 => 0xdba4ac2ea6b915486
         | 18 => 0xec80317d23efd42
         | 19 => 0xfc024a59c579d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x314fc4cc0fe9d4a4029ac4d2f91bc3cb663a676c5d6711a7f
         | 1 => 0xf602f7171735067febd88ee5c376a3426bfdbfd06b3277e
         | 2 => 0x305f1eba4d9a5b668d8ebbc54b42b9f7987b51939501fa
         | 3 => 0x738a00f7cf4adba02092f1a2375ae9a74dc34818c114
         | 4 => 0xe65e6d6a63f69736bcab8947d9ec95c49bd2e871c4
         | 5 => 0x19263fa86d2f91ff92e56bd55a4cabf2c51991f0e
         | 6 => 0x27a6ef47efb01ecc6838d84802d8ce7f3021cfc
         | 7 => 0x39ad5c234740af72ce9b1a9bc1874f597b7fb
         | 8 => 0x4eb4fcc05341f09c092c7a233e86777a9a7
         | 9 => 0x6611cc458c9b9ad12320f907b9e0a13d5
         | 10 => 0x7f0c385037a15cee1465efa3ac6ec4f
         | 11 => 0x98f3cf78e695bd2cbcbbcb58e5284
         | 12 => 0xb329d9990b256203752264da09e
         | 13 => 0xcd261b1eb8f7575950e82a546
         | 14 => 0xe677df8cc02457c9e6e2829
         | 15 => 0xfec4e208688bef95b7086
         | 16 => 0x115c724f6990b0a346bc
         | 17 => 0x12b4a6154483f5eb74
         | 18 => 0x13f296e52c4a9178
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1376f58218174afec5d47c1ff05916802ea2ee10a02397f057
         | 1 => 0x3bad7d7805905fe3c4f990df7867693192d650669b59d179
         | 2 => 0x8bd415a7f824603a4430082bac8531cc4711756e903225
         | 3 => 0x1131a04da9cb60a12389d8c95de68effb1c632d8898e6
         | 4 => 0x1dd68fb595c7e9be7eec9dd11a130fdccc0a67dc38a
         | 5 => 0x2f0069cfe56beb2ddbf851fb34d686269068ef0c0
         | 6 => 0x448be4eb57a035c0a606d5d33dbd1e0ccc04c4a
         | 7 => 0x5df514699a2d93d058ad3c8f3389ac652773d
         | 8 => 0x7a7c65912c1d41288537f34282ae608a3e5
         | 9 => 0x994921001117f5662bded44c350c5f998
         | 10 => 0xb982d5f7c4508053b01a6cd0040d9a1
         | 11 => 0xda613255c6e19df7653ecfcbb9961
         | 12 => 0xfb343f0e83aab9b38b0c6a52021
         | 13 => 0x11b67667cd4a6595a04ec6ad18
         | 14 => 0x13a8147abc3a86f2bbb52133
         | 15 => 0x15821c866c9136ab11a5ea
         | 16 => 0x173ff57279d0c11e4873
         | 17 => 0x18de3ee81f27da91f0
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3db772b9d344a54f67c7314a2d2a03652ee63b393b60a0ca2a
         | 1 => 0x959554cd07adf6b2bafa3da90cfc434e3f024c9c45287528
         | 2 => 0x12c33e73150cfaf89e21c6829dff51aa7a1e54703ec1fdf
         | 3 => 0x210c076f4bb8f89187c16fcb9e28c35a997af289bd3e7
         | 4 => 0x34c4e6e8416695aac36f3efc81c760b7795223160d6
         | 5 => 0x4df7fcc30cb0a3bf084dbeae86d4ff8d58dd98985
         | 6 => 0x6c31dc466c1ec8045deca42c1ca06a262b079a7
         | 7 => 0x8ea60ffad4a8c151f04e55e46a2dd67fe8e3b
         | 8 => 0xb458c122685a21dabb710b686125af6d6df
         | 9 => 0xdc412ffc4745f8f2ff501b2734ba44d3d
         | 10 => 0x105615f71cd00d5ce3e4982577c5d89d
         | 11 => 0x12ed3ed4cfdc9248472d7a934c0e7a
         | 12 => 0x157d29632919e886fb9cc6a48ad3
         | 13 => 0x17fb7e46d4568bcc3342809dcd
         | 14 => 0x1a5fdff6788429e417c5c744
         | 15 => 0x1ca3bf84074ce94c9d70b4
         | 16 => 0x1ec2271f244daff9afe2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x9377b6c1a0d59734d7ee55bfe5893dd2095809e5a6aa89250b
         | 1 => 0x1352fe5ad68a0d811e822e61f057c1b5531e024206e4296dd
         | 2 => 0x230cdfb95654a4c85560a25af729beb559634fc71d1ef9e
         | 3 => 0x394039c9659e93d31f33cf9dfd1438bef2592f968c4b4
         | 4 => 0x563de8710dee4d5b38dfa78f8b75f88e4407c1c8dda
         | 5 => 0x79bacfb457eb23545f8c6c4f81400b3858b8ebb7c
         | 6 => 0xa2ec4c294f3202c52bacb2bdd430b8c86156bc7
         | 7 => 0xd0b71a13009a3100a598e7b905806187cad50
         | 8 => 0x101dc8f631a68197f6e921b67b9b72e65942
         | 9 => 0x1351d1aa1d60557f3f4bd310c94791559d
         | 10 => 0x1694e9c317177e31b0abcbe2e97cb6f3
         | 11 => 0x19d68a5b999769ee9eb8658b05658d
         | 12 => 0x1d0898774315693f52fd889e2f58
         | 13 => 0x201f6c455fc29161c238a97928
         | 14 => 0x2311adf85f3ff8bcf2643ced
         | 15 => 0x25d81d48be0ed27c7e42ac
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x12f35621a1281241d9021be208943c354999eb987e78060e5d5
         | 1 => 0x23e34f87e0f475ac97fe313e3ba28018a038044473e158361
         | 2 => 0x3c752401a3d78ebcbf78d31914fc508b54d6528d5a407af
         | 3 => 0x5d538ca1aea8a427c154c6471a16ed26155a01a802dfe
         | 4 => 0x867a1949f639cbf542091e3e086b52b941af23c37c9
         | 5 => 0xb7390c39cb775ddbeb89b2c14b8c3ab99c29498ab
         | 6 => 0xee625734cd946609014fbaf7d4b3a51d3b22dac
         | 7 => 0x12a8122198b589793f4ab839d032a170b7ae38
         | 8 => 0x16a0a00207283cccb767e30253d51edc0c4f
         | 9 => 0x1ab7d7f91d73aea131f2b8f3e8da55d29a
         | 10 => 0x1ed7d65bd8181abdb327f921fed25b53
         | 11 => 0x22ed77ecbc03ac81343f22966e625e
         | 12 => 0x26e8943549b7b058eb2ec4598796
         | 13 => 0x2abbf09b96180c097213ba280f
         | 14 => 0x2e5d0ba03fb586e0619de940
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x237ff904cf29f8674c39afe12d35299af00bfa036499507bcf9
         | 1 => 0x3e3f27f96b47eb90af38e544d4e6c6b51834bdc5948fe6744
         | 2 => 0x6300ce35e39251e69eecbbe642c1220d8326448aecbbdb8
         | 3 => 0x92236238e44c5c5bad30d56df06a09762c2b0326dfe70
         | 4 => 0xcb34bb22e6bdf757e9e34dcea22150d67571790ad2d
         | 5 => 0x10d0c98626cf32731b901328feb22dac3de34e1bb0
         | 6 => 0x15608c6de2755c1020654936e33595bba1597da2
         | 7 => 0x1a44c3dd14928d47ce9609cb6159068cc39d43
         | 8 => 0x1f5f1f335a88719b40e2d44d04aaab159820
         | 9 => 0x2492f76f27c4b4e291b61f6eaefb2d730f
         | 10 => 0x29c691d36a2b13e019deaadd19618ee1
         | 11 => 0x2ee3b5d7bfa5b3794475328cd5133d
         | 12 => 0x33d7cfcbc14a8c68b731bb55ce0e
         | 13 => 0x3893cd9f7d61e34859c4605da2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3e65ff56309105c66bddb321dc49f2ba24361e59ac1fcf1e789
         | 1 => 0x66eed68c51fbb4fd4408c907c196efc4b91a0a255eea2ec9c
         | 2 => 0x9c442d3b7fdfdecbca4795fe1999981c3d601e761ba299d
         | 3 => 0xde5776d76fe4ba043a4c772a55c8b0377aadc8169dc86
         | 4 => 0x12c2ba8fe9bbea13a37c26390dfe9ec3ea3522980368
         | 5 => 0x184072b2d555189044cb969237c8500bc6729e912d
         | 6 => 0x1e3be5588e3717889eb8ba9b56494c099bb7fe45
         | 7 => 0x248f983c199584a039ed550cafe9077e88aa63
         | 8 => 0x2b16a4581c00554b10c7b2ec3d1e9a662abc
         | 9 => 0x31aedeb7e9a0eeeefd4330479db94bc27c
         | 10 => 0x383a088fa7b9813bb64f72ba7c9ba537
         | 11 => 0x3e9e4be7a465eadc5c14a5abc6e25e
         | 12 => 0x44c6438619924c42b3f9ed4ab075
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x7948744c9a165d846d37e94ac718b1fc09d7169df5891
         | 3 => 0xd945f8160447b780b3602cc7f301c8a98cfb51f4d444
         | 4 => 0x7d8b88cc251e399e16655d0eec5f07786db820d31c4
         | 5 => 0x26c0352e6f9121e7dba7947f50ba66631ca2ef7f7a
         | 6 => 0x7d3577e37da563b4101ed4c2cebdde6b360a4ed8
         | 7 => 0x129ac371cf9956f0d025fe071d41229c3f4796d
         | 8 => 0x23daebf3f4708276ff9776861bc89c5e8a725
         | 9 => 0x3bb587ea03a8329890e99c3675f851e41e4
         | 10 => 0x5987ea36c19da630b1af3727465650f85
         | 11 => 0x7c37cfd2737a39e6ccd663803a037b7
         | 12 => 0xa277912499526af8abc7ef4d55226
         | 13 => 0xcaf691e1db3ffe9eae60d3c8361
         | 14 => 0xf47e8f8f0b4000dafaffd9313
         | 15 => 0x11e0262b43b6124404484ad0
         | 16 => 0x146a3102fcd728071b739e
         | 17 => 0x16daf0c481595d45c453
         | 18 => 0x1929e6545805ce3f72
         | 19 => 0x1b50d91cb7151f7f
         | 20 => 0x1d4b7eb344c980
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xb17dfd63efb7523715b7af62a1bb761559c4af5c65e19954c
         | 1 => 0x28242060f142ed88473fa165b9cc94ed56a0458b06642d66a
         | 2 => 0x127bfd5d38581b9e8d05200648b4cefcc8c24fa18208cbcc
         | 3 => 0x457ebfebe146108ea7b7079addf618ec24cbe9100c5681
         | 4 => 0xbb8bf789c4c616e3aeef531b37acb924c97d756b7fba
         | 5 => 0x196b5c685ba0bc8393b0b5fb9b330e0e6715247432b
         | 6 => 0x2ec74e5ba1d175675b80324694f437c39a6f2216f
         | 7 => 0x4c0d78979e78468c33422997a07a9cb37110c15
         | 8 => 0x7094680ac4df7af692701c56390fa43fa6bfb
         | 9 => 0x9b1e7a77eacaae7c4a36776b37ce9d144ca
         | 10 => 0xca2a7bef093fbadd2c8c6f5802295b034
         | 11 => 0xfc2e23465f47222d5800afd6a2eed1d
         | 12 => 0x12fb9eadd7a36f6002c027d7b7c7cc
         | 13 => 0x1638b70017385b7d9022149bf7af
         | 14 => 0x196942a2dac96d10d9d80dae6b
         | 15 => 0x1c7f929fdeaa1151fbe03979
         | 16 => 0x1f70f2277fd1bac16eac1d
         | 17 => 0x22354cdee252c37f48ee
         | 18 => 0x24c6ce55862210c9ae
         | 19 => 0x272185215706e929
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x80bce738cb3f9dfea18bc231a82519f7abe52bebe7b2e2cee71
         | 1 => 0x28113f76b5305e6403827b297ab47d5050d653e38ff148c590
         | 2 => 0x7d8db1ef78e76e761caba940c2e5a33820009652805bb7a8
         | 3 => 0x12a987515a040e22d1323a71a5fbe3fb46c3bb81100952e
         | 4 => 0x250e88a8809290435b2b47bae6ed2a7680848afc83953
         | 5 => 0x407a859da0f0da9caff0ec348baafd00895211041ef
         | 6 => 0x654b53bbacdfbab76316ccf990b608dccbee636eb
         | 7 => 0x92d8bd829ab3ff3ede58b7d36f6567737b7bfc1
         | 8 => 0xc7c4a24e86bf199bb86bab4453c46d29b4c53
         | 9 => 0x10253a67b3b86643105ad6a724be2bfb852a
         | 10 => 0x140b36dd34ea0a79b7fc748b7924c9f38c
         | 11 => 0x181288efcb716c29d35f91043d878895
         | 12 => 0x1c227e259a738e8ddedc21fa363d83
         | 13 => 0x20261393b01cefa852820c9c56a4
         | 14 => 0x240c0f29a3e75dbb8fe063824d
         | 15 => 0x27c6c73f8e0dda0d3de0b080
         | 16 => 0x2b4bc2e34627a7554feebe
         | 17 => 0x2e934cb1ac0b232322ec
         | 18 => 0x319806b07193fd4e44
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x32be9dab698f687bb40badc930d080daded4558b7b8f9f332e0f
         | 1 => 0x9b0bca3eb71b13c70310e842f087429d8a61748e10d7208aea
         | 2 => 0x169c5edcf0b544643fcaabe1f5d88ffd5e4f9207f67def16e
         | 3 => 0x2c4d7fe8ded0b352a9b18828ecff451b534e9f4869510fd
         | 4 => 0x4c96763160ef6f77bf7d29010bcc7ff19db4ee4557150
         | 5 => 0x7835ee61376e516274a1bbc45c7910242eb760152fa
         | 6 => 0xaeba69d074805171e7d3c89e46592e07b1f09d7e0
         | 7 => 0xeec2329d3a33325742c9d9b87cd6964b7a09c1e
         | 8 => 0x1365bee23b60d4d3d47e01f6420e4f36f40e45
         | 9 => 0x1835e480e522cb06d4077ac2ac203aca8820
         | 10 => 0x1d3a71f99aed71c2e92f39066c0ac1e751
         | 11 => 0x22541f02311b7a873ce4cda0c2862238
         | 12 => 0x2767aff7b548e7324db2870c9bb5e0
         | 13 => 0x2c5e5a11946c3955f1e02ba672e5
         | 14 => 0x3125ab5d1b9c334021b5ff15c8
         | 15 => 0x35af30984a1ff7c8f9262c71
         | 16 => 0x39effe2644af61f5b1c7bf
         | 17 => 0x3de0322ea733b83ca9f3
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xa083414721617481a481ed7b0949cb48795263006e990e45c527
         | 1 => 0x18390e0caaddf60860d44d1ad8860ef6f66872af2b3482c172a
         | 2 => 0x306acf76c5b0970be3504e57e4146952029b4dcc1c110fe81
         | 3 => 0x54f28c6f7fed45ed360d09a1f0ea15f34b44d1220a807e6
         | 4 => 0x8727114083edb1246ffcaa409a14fb295e06f20c82e9c
         | 5 => 0xc70536e0b6a7b3e5fd5e5e32bd1d481cab00a56763a
         | 6 => 0x1134e7cf84a5c233e9070cfadaeec98eb112e07176
         | 7 => 0x169ea60cfc0f1276291c6349e3fad1b5467c288a
         | 8 => 0x1c8518fdc45185b1c12055b35a0a9724dae7c5
         | 9 => 0x22be4909067739a2cbaa641f9a17c5fee28c
         | 10 => 0x29225f0606bee41050e050272e94dd0e95
         | 11 => 0x2f8db4be924b2254e0e13ea497532c45
         | 12 => 0x35e1bf8c9c3f41ae8f690c39d425a6
         | 13 => 0x3c053cfb7a93b044db78d7418d8b
         | 14 => 0x41e3f1277e3a236a2b2de35c71
         | 15 => 0x476e2d3882498da0ab117a2d
         | 16 => 0x4c984011f959aa8e0adede
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x17e9df56b4aa0490d3bc97c17b0aaccba9e9be157eb1144678970
         | 1 => 0x31f27dd892cb5a6e8b26de7b08d0cc457c00f9cf51ddc1150b0
         | 2 => 0x5a3e4b5d3c6e4f176a1cf67038e24597d0b57ce97c6dfb6a0
         | 3 => 0x92dc2d08b38aaa5982e8f1ed23818c463ebe3799a551971
         | 4 => 0xdc77c1c18ee406255bd8922f22a20989c9399f82e8a21
         | 5 => 0x1363147df52e074ee29a904ce7dccb708aed69858bb6
         | 6 => 0x19dec54c5055b86fd1806952fc0331cd590f8c1a67
         | 7 => 0x210ca83bec102ba61a373f4174ccb035ff0a9f5b
         | 8 => 0x28b9e9c4ee881b295e6b55ca86f315d165ff9f
         | 9 => 0x30b4278db2fba4e34465179f5402be591df4
         | 10 => 0x38ccd545535e657d49a915f7f6a1dfa938
         | 11 => 0x40db076dfa1434d496d31925c4c32481
         | 12 => 0x48bc1fd520bb73b12531f4ca86fe84
         | 13 => 0x5053c6db8f684aab6a2b6ba4fc54
         | 14 => 0x578b8034aee4f81014f1fd935e
         | 15 => 0x5e520f6ca29374ea341376ee
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x310ece6348ceb70e1c0251ba5cad7af75cdfbb7cae1bc3faf3006
         | 1 => 0x5c8e6fcdf9f94d79ec5f1a9ca3ebd785a44c11f8116efc469bc
         | 2 => 0x9b57ee55c2a9ad9352086f1516370a46524999735f64d2345
         | 3 => 0xeef4fed763e3913c2b99a91e0dfe031305eddc788a71aff
         | 4 => 0x1573179d340449dcca20c1d4a9c18d434edb6f1b589571
         | 5 => 0x1d22b0b612fe81596ba52978fe6e2ce71e9e540763e3
         | 6 => 0x25cc98d0603054ac61ef000616025e4e43fdd24830
         | 7 => 0x2f34e76a488fdaeb7778649fe62b5bf30e714210
         | 8 => 0x391ce7fd35b37a0cd126d2267f1631de5672fa
         | 9 => 0x43486e50f613a82ef0224e5926cd38335fe9
         | 10 => 0x4d8105bcf6115a6d2a91514c55f0c2c9fe
         | 11 => 0x57977c7c3c77e2af56c78a59912bc7c0
         | 12 => 0x61645405f43b70737391eb9e701696
         | 13 => 0x6ac78561482bf91e311faa729f99
         | 14 => 0x73a7e84eae0c88705d71b745ab
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x5bb48f4fbe09e72ae55b4b2310a8ce653e479833b28c100a73d4c
         | 1 => 0xa03692d727c25c32c515c3670d1cdd930523bfc44ef17c9dfc7
         | 2 => 0xfde95e14c5b9a617f0768129833ae5adaeefb6832642ea5eb
         | 3 => 0x1758a86cc05328cb98eedeaa4ae729f0195d6c504512a2a0
         | 4 => 0x205c8e43beb8af1ca40ed89553c396e23ea8dbf271e7e4
         | 5 => 0x2ab8e63427b5536627311da3f72581e5178681c6973d
         | 6 => 0x3629e15cfe0a88daaef61466ccddf310630051f1fb
         | 7 => 0x42635a7a4dc5a48292a894068487fa27c411a3df
         | 8 => 0x4f18c8ba5cb1abca41c406796f1e5063a349be
         | 9 => 0x5c0288e859e3a30a2dfd87e156fef30ce78a
         | 10 => 0x68e0d8929d3fd8ef6bf37c760f359baadd
         | 11 => 0x757d214d0791eea8c0219955001db7e9
         | 12 => 0x81aa296c6bff883d9617e87dbe237c
         | 13 => 0x8d439dbc4dd76893ab113946e954
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xa0ded6ded08fc5034e9fcd44a2263c138246cded600950b188d60
         | 1 => 0x1086fa7a1465b0bfe9d7dbd95b58e795014d04ef29d266f21efa
         | 2 => 0x1901479ae5523db4592f16eb467e4d751236805af915261cd1
         | 3 => 0x2376bcd36449801c059be37c9d502aeccec704af232a2299
         | 4 => 0x2fbbe8c36752714ded6a92828c5482fb54ba99cbb4d436
         | 5 => 0x3d885768fd4ebdb7bf5627d1379d8fcf4c4113aabff6
         | 6 => 0x4c82a8829b9f4c39254b51297f21e80f158dc5fa42
         | 7 => 0x5c4bab999d337a96fa0c605aa026b5f593647ace
         | 8 => 0x6c86a003faf1f5c12a0c31413ad0a96619b152
         | 9 => 0x7cde6e2b88f46faf9a003b8b8c0a9723d8a6
         | 10 => 0x8d086a4f74212220da5b47447e22c32e90
         | 11 => 0x9cc559912f01a6d199bd81cb78700fff
         | 12 => 0xabe15b0cc0f81d0f8e4048f8c683c6
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1326e7c61e3e43bc6c5b08ce114465bb7bf582b3143daab2
         | 3 => 0x227a353939a71812a6259c5ab7643e2b54803206fdb9606
         | 4 => 0x13a2fe7db231a50bba28676641ddca2cdaa5ce3a9a2a49
         | 5 => 0x5fc9415f5a6456dfdf4c19e6163fea087e5b86579962
         | 6 => 0x1324f6908d902500dbcfe6bffd7efef0c2b0a2bed5a
         | 7 => 0x2d1bffa1b9a91b988b9b34dc0026c8adbaabc9fb7
         | 8 => 0x5644a2f69f24b3b41ea834be5c165e5c3450ab5
         | 9 => 0x8eb3059084512e25e59d560785302c76a552a
         | 10 => 0xd4b52ac7fcefa0bf0f99633b0d77e6f44aa
         | 11 => 0x125904ae603abebfff9b2ac5f1593ead49
         | 12 => 0x17e22ba4b3bfc3085de9baca69ab308b
         | 13 => 0x1db536c9e6165feae52e56bdced04a
         | 14 => 0x23a5304de7db346ff31bdb7c6668
         | 15 => 0x298baa01a47e8fa4873c02d14d
         | 16 => 0x2f4946e601e933336881cf12
         | 17 => 0x34c576985f34f3d360a533
         | 18 => 0x39edc7f9e896f64ed7f5
         | 19 => 0x3eb5125fd8f72fa073
         | 20 => 0x431299e395484812
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1fda51c138e8e196c14240d97fffed24f7b0a3f26dd300e20206
         | 1 => 0x69a5e07f38c47d580e64732332292e05a4ae4f9e208eac0eb30
         | 2 => 0x2edbdb4b2dcc3b7dbf277b3e92d25a2c6c2957b1c2c12a1d8b
         | 3 => 0xad2b9d33b3f390f98ba9a2914ed8570845295f18789df729
         | 4 => 0x1cdc4d25389309edd4475e393f807c3d8c5cb709bff3b3b
         | 5 => 0x3dfe888a962ee2452ce86b0b4b06bd8dc4fe928a25d54
         | 6 => 0x712c7a53af8910d1681b223f5592f5e8c89bd5507a2
         | 7 => 0xb6b7dc944c103b9ab18800c98e1df86326ac07973
         | 8 => 0x10ccff8b199b33e3d021867abb5cd27356a5ea2d
         | 9 => 0x170593d7db2250c4a2da81ba6b98a407e25afd
         | 10 => 0x1ddae90152a444073ccf84ecc2965cee6b7a
         | 11 => 0x25128fe68a6cad1635b48ad73ea32950fe
         | 12 => 0x2c76fd59826a5121c3b00d58a6b08fcf
         | 13 => 0x33d9f383b79354e212c99057c35e4a
         | 14 => 0x3b153d46e36fdfc39c43d0c89948
         | 15 => 0x420a7117a2c574837d7cd2e2f8
         | 16 => 0x48a236115d7c1b61b3cab10f
         | 17 => 0x4ecb5707675a04a6ba5abe
         | 18 => 0x5479ceb490cdfdab586c
         | 19 => 0x59a5e353587d951033
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x15411b640de1b2242ba7e60aa51757260044460c6265ddb149df12
         | 1 => 0x65f76d70be9e3d6254a295d039efaf35f7866cc493371b0f7fe7
         | 2 => 0x1398537d34084f128e368a416a24f6a69b6e43aa9d489826335
         | 3 => 0x2e0160b96ab26997a3456436d91c96d90ff5c8cab8b902f6f
         | 4 => 0x5a7477a7c916261d66c4a4aefb5ba8795b490a2d080383f
         | 5 => 0x9c1fe407037987240dd26afce3332fdef8fadee7ef138
         | 6 => 0xf392ba18c3851b19a8c3a77865b13234f0625618c69
         | 7 => 0x15ef53259217f77b86c0df3638ad06d7fa220ae906
         | 8 => 0x1dad4fe391bdf756361fb9988ea06f52b9ac21c4
         | 9 => 0x262fc2fdddb40fc47bf48006a0231052dde122
         | 10 => 0x2f315ba79d45dbba93ebe91155ee249bde35
         | 11 => 0x3871558c62514f3e537d8629997372f282
         | 12 => 0x41b6de39734739e17ab85b490a4a094e
         | 13 => 0x4ad25abb8e73534b940c39a357fb1b
         | 14 => 0x539d6393fd7dfd0e3d54e60c13d9
         | 15 => 0x5bfa1027d0e748048daa3b703e
         | 16 => 0x63d1f3f60eb3bcda5e734447
         | 17 => 0x6b15078860eec4aa8cb60a
         | 18 => 0x71b89c58a67ce98f5ae3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x812cbe90d4d126d5969790910409f94060ea8dcb045072e433d3cc
         | 1 => 0x1834563aba781ee10347655bae80c7a09c1c0c2a4f732e24f1a90
         | 2 => 0x37c5a3084b2c801271f804e9e096ce07a776ba945bc0f7a2a30
         | 3 => 0x6c39e55f9b6f961e77c6c8b21eba460a0b67cad9049a46a97
         | 4 => 0xb99d1c57fe8a48ee67691cbfda551d963e9b0d4385e9454
         | 5 => 0x1215b0e5427681f974c45bf83221bf99b20bdd98a23b2d
         | 6 => 0x1a20e871bde2a6981bb60cebfe035801f3e01d32a8e4
         | 7 => 0x2382b71085e1803f062acd22bbcee7f8ddfaa86983
         | 8 => 0x2deecfe71874a8526694bcf6b470ec7b5b50d29c
         | 9 => 0x391260e0fd67e6d41c17d6c806deb58a7dd5f5
         | 10 => 0x449d27cc2e9e77d675ddca976642864b59a1
         | 11 => 0x5046bee7a4593594eac0bacf3134bc9557
         | 12 => 0x5bd111d5a10b4d19d81f088171d57a94
         | 13 => 0x6708f83fa5c8466817a4c30a296e88
         | 14 => 0x71c5bd7fabb360ba3ab3f91853e8
         | 15 => 0x7be81dc25a4ef71f9b42ca6380
         | 16 => 0x85590db21e9fcfb1e7644189
         | 17 => 0x8e087d78d8e27c1330af0d
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x191c2afe9c9db96cf3f84f9a0e8930f8056161187972b02e519e838
         | 1 => 0x3bdb0a3d278c4a222311c1caff5c02a58418f2e251c77d87b3826
         | 2 => 0x767b7357d2a767a0f57d347eff3a3695ab9e5a2331032f7aa88
         | 3 => 0xce37da00e8f4a43be7761c0a3febcda4505a386901c2ad3f6
         | 4 => 0x145da820a293ecc1d59e065bf1b772bc2d8e80dcf5c5e031
         | 5 => 0x1dcf1dd8a24286e60cf985e9407d8ecea9d5f3a3831d47
         | 6 => 0x2902e3db86a9f12c7467f3acbf601723c760babb5bf9
         | 7 => 0x35a57d47022b7c3bbfebe469d2f2c127c0d746e8bf
         | 8 => 0x43551d4e2bbe2f8e12e9c941af72ee1823b6d20a
         | 9 => 0x51ae53ae62b485f09d33876f442fec532575d6
         | 10 => 0x60544469d85f0f93eacbdbd363ba05cfbe68
         | 11 => 0x6ef5171234e4e436ebf77e0989e3d6f91f
         | 12 => 0x7d4bb7e16bbb423b6d54a2746951c16e
         | 13 => 0x8b1feaf910b34ecb51cc5125ecd7fd
         | 14 => 0x9845703d7519906eb44f1b1ec22f
         | 15 => 0xa49ab62708aa9aba46be8132de
         | 16 => 0xb007688f254a0d43848e98ed
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3b41a1babeadccd55d219cb12c422a76bd239bed2d6ebf92d95eba6
         | 1 => 0x7a872b47fc23ab5733c60ee01fbabd00c08be03c3dc9d25a0ccc2
         | 2 => 0xdb924c5a1702e8a77ab4666a2d7e549aa0104d008d89ea6454e
         | 3 => 0x162d3b3530b74ac7845d379a74487d4b60edc36d2f083f7197
         | 4 => 0x211653b9b14033dd9a74726978e48781d17b9c5d3a9bd3dd
         | 5 => 0x2e4bca037e09fce954f8af418d51bb630fe5329b3ccd3a
         | 6 => 0x3d77b398c5cc370e35e18542ee568617543b1b0d7db0
         | 7 => 0x4e29c88cf1dc9a561ac7c3d37c7e11a2df87263fb5
         | 8 => 0x5fe885f0b9e9103aa49e40502926aea893069e47
         | 9 => 0x723d8f9e3adc2e343659b4f310316cd66f424e
         | 10 => 0x84bd378512fae5bf2c2ae33ca200d1817c6c
         | 11 => 0x970a366505f11edc55cd6e720a9b7b05c8
         | 12 => 0xa8d6cffbf66f36b072a1d140be6f3b22
         | 13 => 0xb9e46785613899cfa9fa899f747214
         | 14 => 0xca023e894adb9ffabbad5f96f94d
         | 15 => 0xd90bd65c9af8cbac403dd51fe1
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x78b46056febfc340f1be889c8981a3698ec9e373ac05b7f515a2f7a
         | 1 => 0xe1ce166a4d9e6d42172668613d7aea220931407c3ee421823a522
         | 2 => 0x1783fc3286c75de6d20ba5165932f3f46b0881f6c74050cb56f5
         | 3 => 0x23f1a0c9485bff339d77e40adb15af2bd0d86d0fd59f9ed403
         | 4 => 0x3354bf8d4acde89136e9a06922163fbf0ab817849f48c72b
         | 5 => 0x455dc763fa04304e3b54e7f1ad6c7881e0f9a940494baa
         | 6 => 0x5991b33a462135f574879d23148cda279ccc278bae85
         | 7 => 0x6f5fc8647c55180d8ebb6539a8118105116c9b76e5
         | 8 => 0x86337380a316eb25597b7cf04653715b4fb4cb54
         | 9 => 0x9d80662d698e0ee4ef29ee369ff7e59d0bf9f7
         | 10 => 0xb4c9820a1a60b2d1ee4a7516075fb0c93c36
         | 11 => 0xcba3e8ce01d9aacf13b26202517189233c
         | 12 => 0xe1b78711ddc208325e92ba58dc13897f
         | 13 => 0xf6be2514b2b44bed7fb332b0a7d9d5
         | 14 => 0x10a81b63920a2196ec5fab0c67ff7
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xe064e80790253b88944ba74e46cb5f614e36304e4eed531e45681b1
         | 1 => 0x1851a1bdae62b59ab0f48e44db8704ee64abef37fe0a0d394c4ea9
         | 2 => 0x264a0dfd0b94319df17c0c06ccfd50030d1ad12f33e71c8671c2
         | 3 => 0x380019256574416ddfd39ca2978f1191657c0b70a8ad6c9282
         | 4 => 0x4d372216d19b7cc6195125d0b35a4652361ff12b6752204f
         | 5 => 0x6571a9d024a8d2704247c1cb563fe95ea2b35e4c446aa3
         | 6 => 0x8009ca9353f136ac5069c691c849c5d5ff6088d7d62a
         | 7 => 0x9c495e2649f51b345f4ccbcdf45c8052bf8ee8f22a
         | 8 => 0xb97c70c288fef6126daaebbda2921660a9bf383c
         | 9 => 0xd6fd17913a79d0c2d88066aad961ce7dbf2372
         | 10 => 0xf439c1be712d49bcb04d689f489278de8d41
         | 11 => 0x110b79d0ab8efb3cab27c525975fc3bc849
         | 12 => 0x12c127d90743f9641d5f4ef0e8c294c6b
         | 13 => 0x145fb5c56b262ada14de01d73504fe9
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x187d53ce31a9abc22e9bc3187d1ed1f89e96e21188a38819884d55f6
         | 1 => 0x27fbd13be0de55c03b67e525db291baee264a4578d52bc3b555ca8
         | 2 => 0x3c20e8a2941c427d7b25b82a5be05339bca7a9363faab76cdb17
         | 3 => 0x54d06091964ae068a3773a7b4d8d0422edfdbc5a891319dfd3
         | 4 => 0x71977823b67735223a30ab57f7937fbd610e74c4147c31c1
         | 5 => 0x91c202aeaf9ca6958d7eb97271ff95d4323ba647eb4b3e
         | 6 => 0xb477de4a2efbf05c140cb0a2f81ddcb512a09d89137c
         | 7 => 0xd8d73a0576192b49d09868ddb2a2199c675971d9fc
         | 8 => 0xfe0780607972a4fbe1e6bf61843657bfe360466b
         | 9 => 0x12344d913ade8d08619cf49b93929cb4495820d
         | 10 => 0x147e5d3f76e28f2fbf2c5a59a900b9e491ad0
         | 11 => 0x16b5d11b0cf3104b14b1a71c0f4814ccbb3
         | 12 => 0x18d3874078974d616dc3d91127628ab11
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x33e08f6eeb6995f1c081f589d096cea43a641a8134e02a74c3
         | 3 => 0x5422e47053c413831b275f4a141835360a89f0e43837a8654
         | 4 => 0x2db1020fd65bb4adf591dd520b025a8e8557d322b24066d6
         | 5 => 0xd8b2526d2fcc4fdca224e9611efd0f7434378b5514a8c8
         | 6 => 0x2a4d588cfcd777f46b5a5e558f841a214b7fbd237712e
         | 7 => 0x61bb42a3abc00cb47714d4cfd651d631189bb84e302
         | 8 => 0xb7cdd05114a280feabb3657956081ee18bc4b3df1
         | 9 => 0x12ba7ec13d8f0470d327aa3435f6c1f6122af69c
         | 10 => 0x1b8f73d721fd029bfe65b5e8a623c64dfd983e
         | 11 => 0x2599896e710b9d80a8e50d5ac9e11c055bb5
         | 12 => 0x306e67dba152e9cc39bc573ebeb3d87b5d
         | 13 => 0x3ba91088e51d91eb72cf23026638567c
         | 14 => 0x46f116536ef6ce586dc4ec65f441d3
         | 15 => 0x51fd79a0a0ab8d9f18b3140151fe
         | 16 => 0x5c94da9862f5792cedc0e071be
         | 17 => 0x668c3c4c3d6ac9bdbb04f440
         | 18 => 0x6fc5244f5802d7bd918ad3
         | 19 => 0x782b8f44e882fa2b867d
         | 20 => 0x7fb3fb7f27c85f8276
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x554bd4f6c7d8c2513c60fa542c17cb1e766120a4931254d0c0f382
         | 1 => 0x1089439ce36618e2ae8a1fde829ef6902256597b5605be5f856e84
         | 2 => 0x6dee24bc51414c225694e28c898ce59880fb6bf49bf15ee65ecf
         | 3 => 0x189a6aa4a90fe12a42303b538ae02d4e63bdc88cb8b73cde69d
         | 4 => 0x40332cb628924fe862e65016822041f8c4dd0088d3d4135f6
         | 5 => 0x8775b2459b900e28729823419a167ca2205e391772fbbbd
         | 6 => 0xf37266af457519581cda1f48fdd4135fcd6209bba1a7e
         | 7 => 0x18396a0dc2851b4bda911cc60077b2c3f427585322c1
         | 8 => 0x2330fa48550ec188015d2c8c68f42c15fa28d767e1
         | 9 => 0x2fab764b51d96661842db38a8679f7aa2d85af2c
         | 10 => 0x3d2ace0c1b310fbedbfdae736f660250125932
         | 11 => 0x4b36012890867d31a86bc38ff98a27d12a9b
         | 12 => 0x59622f223284f3555db1270804a8ef2a83
         | 13 => 0x675645eb71986b8fa1796c2869c2d7e9
         | 14 => 0x74cb68e24cfd849fb1ba2e32ea7248
         | 15 => 0x818b96ad4f42026e7e293611499b
         | 16 => 0x8d6f883fab23e2f84ad78f6da0
         | 17 => 0x985c5b2378e3535024001de0
         | 18 => 0xa2415483471c68787e4141
         | 19 => 0xab15e0a11d6028044a86
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x34d7a51fe1f03ff397fd6a7ced4b7e6dcfa88e0439933aef7cb760dd
         | 1 => 0xef6e010465cc964981bbc0195430df534e7ac13548ed0ca2fb7c88
         | 2 => 0x2c94dc6d61fbd776c457ac25d209760be6c8e6c88f1db94c256f5
         | 3 => 0x666a344d98ec3a8767f5b365f81470554cf1f6b54054c69dc8e
         | 4 => 0xc5e6073bbc3839f6edd66b23a28efb315730078b626f7df6c
         | 5 => 0x1507f898985b881debed3fea6405d87c969b31aa8bfec644
         | 6 => 0x205fdf3512241166df470187372db178cd68191f025c52
         | 7 => 0x2e14c61c1620b99349c38a2c6de42aa50c5bbf950283
         | 8 => 0x3da5eee24346d522181e913c6bf35edb1fd5b777d8
         | 9 => 0x4e803644a2b5414288843f7ede833c1740ae72c1
         | 10 => 0x6012d61fe6d44ac88fbf26fe5873115c393c4f
         | 11 => 0x71db82269cb82d293f0ad76f64ea0883dd8b
         | 12 => 0x836befcb889ad121c1c3a88f7fde30e3f0
         | 13 => 0x946b1f7edb623da387e9c8ab53cc8b5b
         | 14 => 0xa494406513a050b6e76aedbbe144c5
         | 15 => 0xb3b46dce704efaa415e40bc4f529
         | 16 => 0xc1a808643320862347fa7c908e
         | 17 => 0xce5816291407c268b25bc923
         | 18 => 0xd9b7ddb185c12839cf9587
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x13301967fd7e57399834c14fe520a2c3f5b8d1290a9a0dccaa0c1f156
         | 1 => 0x3776a3d76855583325a00acc10de3ac9a073130fd2019c1b4004d38
         | 2 => 0x7cd44e9acc3b1596121b8d995470655612a00bb5ebe0f2b4e97ae
         | 3 => 0xede67472da1c4584465371dc552f69118a2983a8dedfb9c13d0
         | 4 => 0x191dac8650f1bc7253c6a5964b364c3f2af6125f7e5b2b87e1
         | 5 => 0x26a141cfb7d2c1973eacbd911c5e82eb0d2bf6db1d286e88
         | 6 => 0x3721fe6756c80ddba73f4dd463ae4dd8bf16452edbd351
         | 7 => 0x4a1691fb37fe7812cc3cf97c919ad8e0a2e107295ad8
         | 8 => 0x5ed4de58fdaa3d0f3274342929015091bdf9c06870
         | 9 => 0x74ad1af2d03e4f37339c526d01e3759e4969c8be
         | 10 => 0x8afb7578821ecd5fe2504088aeee651acd1f1b
         | 11 => 0xa1315ec8f92c97adc3defbbbe8108c277ed2
         | 12 => 0xb6d8f9b56d987b4e04f6d5b0fc54e1c2ad
         | 13 => 0xcb94f3896c6a9fbbe8e0648bca029847
         | 14 => 0xdf1e73bbdadf2c45a3b003419bfeee
         | 15 => 0xf14238d480f606d318ed3318fe37
         | 16 => 0x101dd85ffd83e7cb5e6d8824717
         | 17 => 0x110db383d8115f1b01f4d4b34
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3a3931cf92c8c3a1385678107ad5baf4aaf9a05eb161d3855bfc9ce97
         | 1 => 0x870dfe336d5570f8509c982cd5ccadf33d0bd67cc698cf830e925de
         | 2 => 0x1062490ce1309585e4504d9a98dedb0ea97b38f572b2720acd6878
         | 3 => 0x1c108743255608b4ca7874be06b3ea13de2191b126e9a6ed8c28
         | 4 => 0x2bbc3a8097a2aebef7eda1e19218a7dcdc92b54e5dead5a7c8
         | 5 => 0x3f385198671d2ed288276e04b96dc0e29cb6771a74b8dfc3
         | 6 => 0x55fc64797ea4ab5f125d4981e4077a1fdb9ab9a3b4e26d
         | 7 => 0x6f48d5927b9e04125d0898484dd70cbc5619e2f910b6
         | 8 => 0x8a49c543afd0484b48714947922ba70a6431b7f69e
         | 9 => 0xa630a173544169fa8c75b28e7815988b3e006d96
         | 10 => 0xc243724556a41dd2e0e791eb9c36a72f5cc9aa
         | 11 => 0xdde40e64871bef927fab4e0b034835d2fe7e
         | 12 => 0xf891eafe7bb0e49a62561ed66ef1eb0bf9
         | 13 => 0x111e8c5d6dbf7d7141193f46423c3223f
         | 14 => 0x1299dbb29356c885b1c6d4ad1b8edde
         | 15 => 0x13f7bc379cfd2e9fee0b1dc4796b3
         | 16 => 0x153602997624ffe7ccefacef083
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x871f5f85b3f76ca816727edad45906b6b00b48e3dc0adf6ebe6107db0
         | 1 => 0x1114026a20e51afa4bda1c90c2399733193073c664ee1c4ddc54003e
         | 2 => 0x1e14eeb10f2b4d2c1366f610f500f857d65ff446100d9021867db2
         | 3 => 0x2fe8d9ef934b66edee6c2829ceb1da347d4a62ffdb91316651e0
         | 4 => 0x4690528d2d9d08d279d94badc987d3219de33fc8993c70e5a8
         | 5 => 0x61945a8052e3b1061cc74c36f27e2e4bea5a1a7562bbea4f
         | 6 => 0x80277bf13176afce823012fb5fe83b9d4de1b6c0412847
         | 7 => 0xa15048e3869c405738f9f7d42c761103304a8f6f7150
         | 8 => 0xc40d3c0114d5707e655ac46e4985235b25d017bd09
         | 9 => 0xe76ce8456c8cf56f87e31b4df1b0c527ed6eca75
         | 10 => 0x10a9b566384cf813d980058d8a5f9c872e63366
         | 11 => 0x12ce76e9bd51541414d6f5e2cf2fb7f5a7510
         | 12 => 0x14dc3534726b8611ca47700b6d6797481fb
         | 13 => 0x16cc1e777ac4ef9b598d6fa0238fbd312
         | 14 => 0x18993028c47ae08e03f73099565ad48
         | 15 => 0x1a3ff3c0a482bda11e4ed97d77e6e
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x10fbe4f94ec3a0b56f599365ca0ca5f929854f5917a43853b987563acd
         | 1 => 0x1f2babf742baa88bf0842a6cfbb8dd0e631bb1d3663fec362d43b9e5
         | 2 => 0x3322f9a1525e68c8baa6040d08816177e5e4c185c5b906773437b3
         | 3 => 0x4d1d54e8ed05d6ef6d564936c162b3b316c224da2a4a4526d88c
         | 4 => 0x6ccbd7f817363f9ed46222198f62e331982f6bd71f11ef1531
         | 5 => 0x9163671c609f418970bda794d11101dca2ab891135ac335a
         | 6 => 0xb9c9e491afa4707c1c2fae5816dab3d5073d78c098662a
         | 7 => 0xe4c5862a201a901d2a64c68c0cb553dda610f3ccf8ed
         | 8 => 0x1112138e5fb739ea9c7f5c33b235328a5936824bd46
         | 9 => 0x13dc38259a9ebc401cf77774676b350e96a5c6f3a
         | 10 => 0x169ba162535f44904977238a2fa851bebf9021e
         | 11 => 0x1943d8be9f0c5add528c63e225c836593826f
         | 12 => 0x1bcb0446f7cabe2a24c3fbd8bde4bd1828a
         | 13 => 0x1e29abc161e1a798203157712eab4eb5e
         | 14 => 0x205a6c1fc98427a7144ea504c17cc95
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1f3e3af084d406da2623adebb7ff403d323514c4f8370493d9231c508e
         | 1 => 0x3543b866d6aaac6267d25cc1944264ca37b4d5fd20bda1a78197c9d5
         | 2 => 0x52ac004530f5c45c29543d62dea5c8ca1c9fbc34d64379c2b8b121
         | 3 => 0x7763e51f9ad5e7a2b3efd17f1b7b5a24d4b7424b21bbc8657232
         | 4 => 0xa2bb3d2b45985b59c4c5e28527981aa0cc6f5a3cff460237f8
         | 5 => 0xd38568bc1cdfcf76ff394a11edac887b22dc838300afa287
         | 6 => 0x10850f758941ceb4ce08ef170db14b58c79186e503e3bed
         | 7 => 0x13f9ad5b438edf29d728082a21d8a4dfdff080f028cea
         | 8 => 0x177f2e107c2789319140a6cf0c0a21fa7606974f0c7
         | 9 => 0x1b0116d43b7443fb624695332649865c15cefcfd6
         | 10 => 0x1e6e10f328f593be05a1a8d31e15aeb67981917
         | 11 => 0x21b808fa887d0debbd39f8848af2957df5ed0
         | 12 => 0x24d403f61428c4dfac29763580e0143fd53
         | 13 => 0x27b9cf1263bfa03bdb078ebaab1b08738
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x361068a1ba0a3c6f9d391b630adb7cb2727a8c862eba3473d6d7f921ec
         | 1 => 0x56ebf21c54bd29430662385831e944014bca3e18819bdeaf4ffac97a
         | 2 => 0x80fbf8c97a0cd72e6b2549769520dce33dc2967a72fa1a32e940df
         | 3 => 0xb3c53888785c66711c3c03d98fb2c68627bf0c59c019f4946b8b
         | 4 => 0xee2147e4603035e99f222f3d9f34bbdde35cc8e044e7eac9d3
         | 5 => 0x12e714f62c67a9e7854db68102026384c9e0a819f72c6d4c4
         | 6 => 0x172defc46535a14e81aef6bb8a0776469549231c29589d3
         | 7 => 0x1b992d1a3ca5df48e181270a0600062f8b7c4e33b2dc0
         | 8 => 0x200d89ac13be891d3a592afe40a9924dc86eec797b8
         | 9 => 0x247336c2f96531f4072be44edebe7151f81bfe3a6
         | 10 => 0x28b657c85f989fdd64c5d43f7487694a9fac11b
         | 11 => 0x2cc7027f5a3577b317220fc97cc2cb12a9691
         | 12 => 0x3098f8009cf9c20861d45e392d781ac2241
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x8fd92dce085cb9a53ebf7d20cf22946af2f970b5e2b6b1f7645a
        | 3 => 0xbdb13bce69f091549425c9c9fc97406700a06f0a878da60d8c5
        | 4 => 0x5d25a8df56de7ab268dca845ed3395e80377d532387b6a4b38
        | 5 => 0x1922584642c19d47d8c068a5f8889805e3deedc0516f59995
        | 6 => 0x48ea9dbff75951ac1ede108142e59077464a591f4a3357b
        | 7 => 0x9f8b88443cc63f69fe4b9561deeaf07387eccc9e7343d
        | 8 => 0x12156654adec0cca263a94991382d185bef5affc2370
        | 9 => 0x1cb7f2c7ff8ee994e88f65c9376157f490d7c369c8
        | 10 => 0x29528a61f71cbef91f41388ade64aa690996a836
        | 11 => 0x371ded216167facd610789cadb54ad5377dae7
        | 12 => 0x45437b4646f00dfe1e906d2690496eb64eba
        | 13 => 0x52fd4868a4b62298a5b39c6468e9db6788
        | 14 => 0x5fa903db059469fe624890e8ce7b413d
        | 15 => 0x6acf922efe775cebd0be183ebc638c
        | 16 => 0x7424cdee546778eb0a97d5a4c023
        | 17 => 0x7b82b718d0d253a1f8dfb57e80
        | 18 => 0x80e28aee8686879906326cd1
        | 19 => 0x845563df085dca6ebcf67e
        | 20 => 0x85fd52bdffe1b9ce649f
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x1d493615876c9f1cc956af7f9f54c6568c02e1fdc1ddb43ee10282d4f
        | 1 => 0x2794f80ef35d434bd4469f9e651044b5cc4cdd9338b39c9930572c0b
        | 2 => 0xe3a8d733206c4639040693cf25c6be344c23061a9d94271cec7ada
        | 3 => 0x2e6a108dc60bedd5e473c2b32f265ed50d389cfad93217856f89d
        | 4 => 0x710feda13517b531e1bf47b7d6145e9a1cd53554c401c54a161
        | 5 => 0xe2a21a69d1a516df049c3b5933aef5c5f6f216e2bbce55814
        | 6 => 0x187d6ee1b56b322bc45b76ea86a858cc0dcf6883dd34d08d
        | 7 => 0x25df65ffd30f344e186e8308f9b3c8de3915c70bb644c0
        | 8 => 0x35bfc1c721c9b1713828c369f69a2b8b496cf442669b
        | 9 => 0x47491c151311d99e9ee8dcb8c806cbb3d4d9c3b720
        | 10 => 0x5988060fcbc7a4ca0cd203dfa95b2938c3cb600f
        | 11 => 0x6b8e70285f2d5e96e17981e2d640e5eb4d3152
        | 12 => 0x7c8cbc6891e1696c2aa787349f6bf0667971
        | 13 => 0x8bdf5d755feff4ca1f12df9e09926f03cb
        | 14 => 0x99130b3e8fb403d21cc15cb6128ccd86
        | 15 => 0xa3e28a30133341f71dcb8821a70748
        | 16 => 0xac30c2e42be6cec10b78a20ea175
        | 17 => 0xb2013bcf472b9f8cd1b29bf18f
        | 18 => 0xb57053d713088b07720d1e14
        | 19 => 0xb6ac0c515ee8816e14ba96
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x7b108316d75a965140cb77fd97c24cd5f1ba160b0a6e8b2e18515cb13f
        | 1 => 0x1ee49b5a00b00efb3e379f26c544b9abad9374a0b64908764f04dcf67
        | 2 => 0x543f9c81939f4d67aadbd528f7c2c9d02c2970cf0b1c9844c4368f4
        | 3 => 0xb4cbdd2ef4e8c8a95eb27bda1ee7c3c8a2929e3cca3abceb4505f
        | 4 => 0x14c59e0d94a6c893fda20f5b7acb2998f8baed5711c95c5fa3f3
        | 5 => 0x22084d5a2f8c182f1b8d14216d31ec919c0ca48cee5f26d223
        | 6 => 0x32e81beffb4e4b1da058f4f28d6625ef58b9391a586794e5
        | 7 => 0x46c8b920c18a2c20fd127ec90162c49fc03c315222c862
        | 8 => 0x5cbd1af4a40acd8005c1f53cae5d165891366ca83f02
        | 9 => 0x73adc730f5a22d4353f7fe5d518ad22bf3ef3708ab
        | 10 => 0x8a7f9625bc148304b191d4ec84cad3ea2b464c87
        | 11 => 0xa032a8be5ef9c1e377cc9e2d77ce7e5d08b166
        | 12 => 0xb3f5d7b5a115c46fbe0be016564945cb863c
        | 13 => 0xc52f2676f4d2d7fa81fef5c05c00a02f44
        | 14 => 0xd37bdb8a8f2203122afa284c9bc8de18
        | 15 => 0xdeab42b74c1a412b0600b148182482
        | 16 => 0xe6b6a6ae03076c6c774134e3482e
        | 17 => 0xebb859fb1e97167abaa596e573
        | 18 => 0xede2fcb1ddb92179e6c86294
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x28741ffb312acc42cf5a533bc4f7679216c256e357e8e2c034d71c6349f
        | 1 => 0x6adeb441d8446e706c3b750dbf1a6223956cdc7d54d81e065e7724042
        | 2 => 0xe02759139aaaad5ef8c9e1b8a362e6f4f70c519fc151bc7d69ff41f
        | 3 => 0x194f7b2494c80148f9198d292df3eb45d072346f98d73f75bae235
        | 4 => 0x29181b4a7dcbee4cc24cdf59a476505053aafa6a6e9a9a8271a3
        | 5 => 0x3d52ac9323d9f1d0f09c89f324a50fc9c061ccd582c6f51e27
        | 6 => 0x55697a9a30fca3e82a8988a782345a7a57c00d5dcd3e64f1
        | 7 => 0x705e0f4ccdd5a631fd5344d23aa3f75c8e543fb9283439
        | 8 => 0x8cf17a15d3641b3cc248ed4f72f02326e9743829318c
        | 9 => 0xa9cf609345acca64ba9b66151e5c1e09fc476cb5c3
        | 10 => 0xc5b4d380400452f9b7e63c33c21334da26424414
        | 11 => 0xdf8c92309118200e29d2f81b0900f1980c1975
        | 12 => 0xf67ed0aba70f9f2407f9044c8dbc32ffc85d
        | 13 => 0x109f610f22b60409abc644dc07cf574baff
        | 14 => 0x1199c1b05b706f8f4092c0f3ab60535a7
        | 15 => 0x125522ee204f78aa40244d0cd8e5ca2
        | 16 => 0x12d26f3b71962ffd6e264cb577395
        | 17 => 0x1314be85476bcae7b33ede261ab
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x735a69831783151f53c82f812eb612a84f893a544b43a691d77f95f7e2b
        | 1 => 0xf87766f3e20ca679111a16ef5d391d420e4ac757b3ccdba236850d12c
        | 2 => 0x1c6f8d8098192810ecad2e049bfb9683d3e35b85879426d6be2dc567
        | 3 => 0x2e9b9ffa099655423da6afda5a5d33f2574e28da80e66f25d991fe
        | 4 => 0x4642ad7710a4ff40b981bb158da8b93eaed09ae87378743d245d
        | 5 => 0x62f0b02697d5f7bcda3be7973d5025cef4efbd5e9c27a81ce9
        | 6 => 0x83a140c5a536c6fbacf3c38c39e74a40b85f2441f9e38c99
        | 7 => 0xa6eee9628b820c9b92f5d784a81efbd2f93a2530e4bb70
        | 8 => 0xcb445b8c7516b9f7729824fd6adeb1395d8620969383
        | 9 => 0xef0c09db81ac5d52937d11f81672a2c110d602e2d6
        | 10 => 0x110d75ccc3c9bfe97244b8682511ebdfda2cf2808
        | 11 => 0x12f78cc689411a79489ce7833fdfd1d21056f2d
        | 12 => 0x14a106994d7bab1b2657bcfc9e938407582c2
        | 13 => 0x1600d49e441ecb83ca76e35af88e601e265
        | 14 => 0x171274eab111f1344a4b6e15593fa9d7a
        | 15 => 0x17d548ce0878a62d870ae993470ea90
        | 16 => 0x184bce359d983a5df13cd7583be9e
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xffb0b48a3020fb1f9c878c392e66534a1767f9e1b169811a037cc8a2f9d
        | 1 => 0x1e5a4063105c9ff65e0bf6b2c36fe757574d18fb4fbae3747389bfeef0
        | 2 => 0x32e4a6a4e03c6a95c77239d1f2c74f81b355f904207c6b94e9006dd0
        | 3 => 0x4e1316a1a41cf44deed934b8be52020094182b96d8b59b6aa428a4
        | 4 => 0x6fb94caa8865a1caf9ac0e3560ce1c83c642a191b750f05a4e78
        | 5 => 0x96e793763c084fd774523d973d61e15f644bc11736d512f0b8
        | 6 => 0xc21b9763bd0797d0cbb7fd9d7922a1291c9dcee9af8718f2
        | 7 => 0xef7c798455030ef36eab3bcdb72587764acef0194bd59f
        | 8 => 0x11d15134cbaa0a2e09414f1c7fbd60c9f1b0d9786922a
        | 9 => 0x14907f49185d631161da2abeb3003d9ad21e96e08fd
        | 10 => 0x171b6e5debce4133032a7bbe4261da470abb9e6e0
        | 11 => 0x195dac25a9b57820186546e76cd6b13316c9c12
        | 12 => 0x1b48c8eb862ecbfaa782c35e35a5ada81cd54
        | 13 => 0x1cd431e692c8c71fc48b754e111e1e1239d
        | 14 => 0x1dfc938f20d6d05298f73941c62a758b9
        | 15 => 0x1ec2fbf613361f8815c23347dd1991f
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1efec218953167497397127473e84ea678200aec77fa8c3ce260248b9675
        | 1 => 0x35e677c5b6f37c779df2c16cc68e1912bc8bac73b6eee81d55a260479a
        | 2 => 0x54c3358106aa06363bb42e1be6fcabbfe0354e84ee10c82b1ed471c4
        | 3 => 0x7bbbb974f591d8a80a51b889f0bcad5b4cb87eabafb5645897aeb2
        | 4 => 0xaa22bf544eb32f9bd6d09d1ee254d240d6a011afe0105246937e
        | 5 => 0xde7388005f69de6d33ed03136365f5533fb3546fb6765abb3c
        | 6 => 0x116982a080f28737b3dae7fc5999a2fcac654070bf3806beb
        | 7 => 0x150337a59f69841dae2713d3de70a10ee5c85aacfdd24d9
        | 8 => 0x188e487c435e9e16842c899f225c1412ed5061374ce38
        | 9 => 0x1be7eaeb1bf66734d384baa8349ff5533d52683a695
        | 10 => 0x1ef30f89f0d9291460d4fe1faff79afaa91c47871
        | 11 => 0x2199b2f0b2e9db09f905fff8c71b77b62ef208f
        | 12 => 0x23cd2e1dd735e2183de0f939cc84159d1ae29
        | 13 => 0x2585c997994b7de34bf7ebc062fe560ec5b
        | 14 => 0x26c1dad80e093cd326e02988e3e6a5618
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x37598078c558dae67b146fc1321285d57124fb3a3dcf6a7849fc85cbdbe9
        | 1 => 0x5a0c724a137dcfdcb926ed561a18f42775a21952b056dd1cad214902bd
        | 2 => 0x86b6fe72008e51c34d4bf8e5caf1c2d73a9aa512fb7f78be22fb0103
        | 3 => 0xbd0875c0b3d7d2a9755c97dce62195d57315e53787421c5a5e733c
        | 4 => 0xfbad150b61ebd9dd20cfa55d094d34f520e23ee5c290af94b6c5
        | 5 => 0x1406a5d1dfb22ebdfbb8307d4bf00f16acf6d31cb18e5052aa1
        | 6 => 0x1887bccc545e3f96776f695d699e520b3a70d064e76be02c1
        | 7 => 0x1d0ebbfcb395866a43e0a560ab71f55063c54c17e4a5ca1
        | 8 => 0x216e02504e14ffbeea5b84a528ca6bf6cde075002c825
        | 9 => 0x257d6128fe80a40d595ac8479c7dcb6dbd51bf5be15
        | 10 => 0x291c83208feec06fdee55bfd310c80596a8b50cc5
        | 11 => 0x2c34020cdf5bd8657e5c2f4bdf7d9d89100042f
        | 12 => 0x2eb566ede07e0e5556e12531dc442e1190c7f
        | 13 => 0x309a66b1632fbd31c655bf0fd81d225beb6
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5d6bf8c836e0e4bb556033d40584f3ddfd1262b2ff6612c361adc53e6fc9
        | 1 => 0x902c6a7380437f8591b0f7d3da3f03d3fbc29a7ef02054d290ce462e64
        | 2 => 0xcf1e5c62af915becd877f83b4b27d87146c237e771a194e491ecf529
        | 3 => 0x1194a0a1ab791f7a739f4d20ba3fc460e10fe2268359cd930785cc6
        | 4 => 0x16c86d93a683fdd778ab52473a67d4e0906ef05e3254c7bcc53ae
        | 5 => 0x1c5bc8d03ce75e92b96f2ab33e2e67cda4291536afd410e7d4a
        | 6 => 0x221582ed6c20d1d3b93df94a7dd55e898943e2951e2c66ffd
        | 7 => 0x27bb4de5cffb7a0d93f9bf59854112cc31c7fcee38d956f
        | 8 => 0x2d1717b3da8c800c85c220828d1e857d85850d5310a16
        | 9 => 0x31faec78f1a30ec4969536fa443e131ac2be35f4dd1
        | 10 => 0x36433a79b568607d41cb0df0872ef253b2fd96acb
        | 11 => 0x39d797e3288995be471fa52643667aebc0734a6
        | 12 => 0x3caa5d5b1259e25d92e2e8c7b763cbd14a57c
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf20_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad20_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf20_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf20_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf20_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf20_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf20_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf20_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf20_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf20_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf20_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf20_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf20_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf20_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf20_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf20_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf20_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf20_32 8 15 16
def radBank20_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad20_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank20_32.get ((j * 9 + k) * 32 + m) else 0
def quota20_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,74375,30208074), (1,1111375,55381469), (2,36251213,63901695), (3,1653,4030)]
 | 1 => [(0,74375,30208074), (1,1111375,55381469), (2,36251213,63901695), (3,1653,4030)]
 | 2 => [(0,74375,30208074), (1,1111375,55381469), (2,36251213,63901695), (3,1653,4030)]
 | 3 => [(0,74375,30208074), (1,1111375,55381469), (2,36251213,63901695), (3,1653,4030)]
 | 4 => [(0,74375,30208074), (1,70824890,387670283), (2,1895345483,2326021698)]
 | 5 => [(0,74375,30208074), (1,70824890,387670283), (2,1895345483,2326021698)]
 | 6 => [(0,68375,10069358), (1,498453071,775340566), (2,4381010,12505493)]
 | 7 => [(0,68375,10069358), (1,498453071,775340566), (2,4381010,12505493)]
 | 8 => [(0,501265,10069358), (1,30046504,35242753), (2,551,5642)]
 | 9 => [(0,501265,10069358), (1,30046504,35242753), (2,551,5642)]
 | 10 => [(0,850938929,3937118978), (1,3086180049,3937118978)]
 | 11 => [(0,850938929,3937118978), (1,3086180049,3937118978)]
 | 12 => [(0,7118832289,15053690210), (1,7934857921,15053690210)]
 | 13 => [(0,7118832289,15053690210), (1,7934857921,15053690210)]
 | 14 => [(0,58039180929,87311403218), (1,29272222289,87311403218)]
 | 15 => [(0,58039180929,87311403218), (1,29272222289,87311403218)]
 | 16 => [(0,294755,362297), (1,67542,362297)]
 | 17 => [(0,294755,362297), (1,67542,362297)]
 | 18 => [(0,749,806), (1,57,806)]
 | 19 => [(0,749,806), (1,57,806)]
 | 20 => [(0,1,1)]
 | _ => [(0, 1, 1)]
def scalar0_20_32 : ℕ → ℕ
 | 9 => 0x54a17ed22b369993391f3420dbc2666ff02ca
 | 10 => 0x8973999691bd8c696d47515e862fc59800462
 | 11 => 0xd8e5424b729a89dc78ea949c2fe356811b468
 | 12 => 0x14e5a64e58e4e18f39635910d4c7050ff78297
 | 13 => 0x1f98d708a597b216a780fcb4bd40e927e6a64c
 | 14 => 0x2f01511c66df3c604676ae69b1471e29d5e19a
 | 15 => 0x44f6aa1d3d69f89de75a6f93ab92c371bfda1b
 | 16 => 0x63f99e60ecd762d2146a0ba02abd1e1ee31683
 | 17 => 0x8f6cf1b13a9624ef376b25a8e141c927785d21
 | 18 => 0xcbe085040278bb4356940094339834e7dea757
 | 19 => 0x11f743da0912e7c728c93ef6287639b83aea476
 | 20 => 0x1925a0783d1c38a03d7d36c2e35762c061a6dff
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_20_32 : PairBank := eval%
 buildGuardBank 20 9 stateBankCell gBankQ20 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_20_32 : PairBank := eval%
 buildStepBankFast 20 32 9 15 rad20_32 quota20_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_20_32
def bankAt20_32 : ℕ → PairBank
 | 0 => bank0_20_32 | 1 => bank1_20_32 | 2 => bank2_20_32 | 3 => bank3_20_32
 | 4 => bank4_20_32 | 5 => bank5_20_32 | 6 => bank6_20_32 | 7 => bank7_20_32
 | 8 => bank8_20_32 | 9 => bank9_20_32 | 10 => bank10_20_32 | _ => bank11_20_32
noncomputable section
def V20_32 : ChainDetailed.Page := pageOf 20 9 bankAt20_32
def Oe20_32 : ExactOffers := exactOffersOf 20 32 rad20_32 quota20_32 sharedEBank
def O20_32 : Offers := offersOf 20 32 rad20_32 quota20_32 sharedEBank
def G20_32 : Mix.State → ℕ → ℚ := guardOf 20 gBankQ20
end
end Uniform2754.ChainDetailed.Product.Cell20_32

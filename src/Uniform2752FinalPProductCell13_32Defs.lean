import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ13Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell13_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ13
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad13_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xe00e2d4e5c57f7fcce9a6154b571f383
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x4e47131fcc133dbca0f2e265960a2c2d46
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x225e70bbc5603df17392f70a3056d20097e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x728316d938282790b9d139186f64a04186f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1198e1711eef45245a7d8c4f41d34475bf76
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x24e1f89ce7a2ab3c41db0f7f0704577a008b
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x4613de2a82a35b7b2acd4361abadfb7ebf8f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7c8d34fdfd0843fd052c9194d504f7628684
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x3046897843ad4275bc580462c0748918e02
         | 1 => 0x2ba7d1bd60cf34434debc94f533c48bc36
         | 2 => 0xb5896eab4d381c7f46d063919d48cbed
         | 3 => 0x171855c8d11e640594388c46493c559
         | 4 => 0x211c56f39e26682dd93ea0ddb7bcd
         | 5 => 0x23b54d8ddc9bff8093b69c056ac
         | 6 => 0x1f977f2bb5439573e758f24da
         | 7 => 0x18727b8597f8bf3c5c30b25
         | 8 => 0x113d702c152692a7aff01
         | 9 => 0xb5f5b37ff36addccc1
         | 10 => 0x7239948122b8af68
         | 11 => 0x45094a479902c5
         | 12 => 0x28807c98f8e8
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1399a5bbceec93875b2a7d2501efceeeccdbc
         | 1 => 0x3db7424506d5bf604d7c658b812e1b674c9
         | 2 => 0x6eb27c4ac264f60c8e7cd95d9569f4435
         | 3 => 0x95031d5c38a9e1e7a23b018db97a2e9
         | 4 => 0xa5ae9ba92fc4234a97cb6a0503673
         | 5 => 0x9ab39804e0f338763561194f515
         | 6 => 0x7dbd2b7ec73f2b65036b887b2
         | 7 => 0x5c407d1cf4e7b19c7c00669
         | 8 => 0x3ec934491ed3f9c014913
         | 9 => 0x28675b5c5219480ec23
         | 10 => 0x18e9a6b192fb3e104
         | 11 => 0xedb6cf897bafec
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x791c806677cb2006618edcdf5924c844d6a58
         | 1 => 0xf4776983ff75cdd67230e8a12aac8b01f84
         | 2 => 0x1554b99bbd3eaf052b70363eda56f76991
         | 3 => 0x181c1d91ac52a31a1ec25fec107bbcc3
         | 4 => 0x1773940270b15edd2196a8af0f13bf
         | 5 => 0x1401b0998bfe1fb64f8acc241cd3
         | 6 => 0xf54707aa924e3c0e73f4c7e3e
         | 7 => 0xad026b4b181c2b4ae4db76a
         | 8 => 0x7296923738444d0f2ff6b
         | 9 => 0x485123517b2345d0daf
         | 10 => 0x2bf41d26189d50a8f
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x17fdf210e3c3a3ccc325fb07b38282bb8e0785
         | 1 => 0x263340568ea2d5bba8982d1a7ff5b9bcffb6
         | 2 => 0x2e3b4d7e1e5d39fe7a95aa0cd133ff06d2
         | 3 => 0x2f16e42fb78e3f0b14d08b295ae5f093
         | 4 => 0x2a30f649ef52c30b7f3b0b6dae962a
         | 5 => 0x21e81b1d64d03f69bc2ba3277566
         | 6 => 0x18eb1cddc8f4e43df6146de605
         | 7 => 0x11118691cfe54ead940609cc
         | 8 => 0xb11b21ce7526bbf536523
         | 9 => 0x6e0c92f5b982708e87b
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3984add4005ad3c5201bc44fec17268f54ab45
         | 1 => 0x4e6d734b174e7847f04c65c617a01cdb8488
         | 2 => 0x55e33aad67cca838e431c5f248060d4c94
         | 3 => 0x513252bd8c185a75a77ae16e70fbe79a
         | 4 => 0x4492d63e331072c2cec9e876c963e5
         | 5 => 0x34b57805607cfe1dc6afd56ac936
         | 6 => 0x258041053e3f7acd9d65e9d229
         | 7 => 0x19169b5559b53de8edb49965
         | 8 => 0xffd244be6e1d7f7fc0050
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x76c165f0e05e2c1d06196244fcae92ee8499ab
         | 1 => 0x908df308db406d2f1d70301471f4198a4800
         | 2 => 0x92932fb68942a73d9d5b3b4d2e8c8ffc2d
         | 3 => 0x82b70282958aae0e5a89799513cbb356
         | 4 => 0x6967ca5d2c85ea4b852f776e444864
         | 5 => 0x4e328efa223248550e343430bf99
         | 6 => 0x362e5002c22c98b0b06ab0ba01
         | 7 => 0x23899d55474b4daec2249c23
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xdf6b0864512d1777671fd8f755615a3eb37650
         | 1 => 0xf8ddbf2e260eacf48f1a6b3c3e17b27fd349
         | 2 => 0xed10273d6c24079ca731d297d07872096c
         | 3 => 0xc984c47a7ae6f57e3a0a050c7fa5c7e7
         | 4 => 0x9c73d383f796d7aebfb6e581ed7a39
         | 5 => 0x70b4f4f70c47cbe7016c0657b1ab
         | 6 => 0x4c5d83e0b5b0f6a42d42a784ee
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x18a5aee651afef61ebc48933c23bbe3e7199152
         | 1 => 0x198a579a69214216f198a345579a79753de1c
         | 2 => 0x1716b75b41ea9df3a07f32b7053c2511707
         | 3 => 0x12d8ea8468b3f725c94cf26dd10c7d2c3
         | 4 => 0xe2bb602be01d9a4a703c5507db89e7
         | 5 => 0x9f4ccd3c45ccb11845c2b6799eb0
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2f5e5076e9e4845288e7030adeafd64cc
         | 3 => 0x5d02b0fbd54e76e0cff8ac267c2d4568
         | 4 => 0x380aabd3463ea846236272d60cba081
         | 5 => 0x11c99769de90f3d4884f295bf6d19e
         | 6 => 0x3ae0fc98a7381cd757311c316775
         | 7 => 0x8eee19fe08d7844695b5c6507b
         | 8 => 0x1185c7977f99d8d8ccfe0452e
         | 9 => 0x1d9edabb86add5173b07c1d
         | 10 => 0x2cfd950cc79bdaad51538
         | 11 => 0x3f208b5b77d717a6e4b
         | 12 => 0x5363e8d21a4c3d3f6
         | 13 => 0x691b726619d18cf
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x434fca20c47194ce512f3d1c997773e844b5d
         | 1 => 0x10c3e3412e2802f7088042d4ee635752e04fc
         | 2 => 0x82f0f77fdd7316cf9093887c5d0093bdb2d
         | 3 => 0x1fbbe756e25b30cddb9390e5c135cc7371
         | 4 => 0x57979c71e0091d80c7c56614bd70b64d
         | 5 => 0xc19069563e6cde6ee1394d905df6a0
         | 6 => 0x16a26243d3126644f9257cc647de8
         | 7 => 0x25570517994fcfeffc81e2f3bc1
         | 8 => 0x37fe090bce1df2131e880e19f
         | 9 => 0x4e0a7d8877de9362adfc9e7
         | 10 => 0x66c32afd4c2f7b57b2787
         | 11 => 0x816178f78217d96bcd2
         | 12 => 0x9d25ba28f1e976bb9
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x362164ab46b012b3c9ef03004fc4a77df276488
         | 1 => 0x11bb5182d86dfcc1ccbc5096fc27084ed5502d
         | 2 => 0x39475d2f129e4902d64b288d66d7b14b0120
         | 3 => 0x8b55b9666633de8b21ad829003e553958e
         | 4 => 0x119cf94d793b2d212b0b0a50d32f467a3
         | 5 => 0x1f22c2252431d28ae5ea2f7abcf1e04
         | 6 => 0x319a89e58445254acf506845d4792
         | 7 => 0x48d18102a9c40f1a95f7a454b83
         | 8 => 0x642fb210c916a2e90de5557f5
         | 9 => 0x82e289ef55f1af8f1f70712
         | 10 => 0xa4012e8d4704e5a70660b
         | 11 => 0xc6a5f8b1b7289360abd
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x163c996e742d6062f9f1f19e5cfe0bbc0ed7f63a
         | 1 => 0x46439ae46478b60cc20050c5b32ef859a8e784
         | 2 => 0xa7e25145ec18eae799611f52f02161aff1fd
         | 3 => 0x14f41408280a68341e257cde847a7915a29
         | 4 => 0x24cf98c336c0ba2d0471160900999b838
         | 5 => 0x3a99a0b4b61bc6832c00e0dc42f8086
         | 6 => 0x5642a3cb5f10c205deda35009de61
         | 7 => 0x7739ad664ea94592aab7ddf4167
         | 8 => 0x9c98852177c87db0d437e64d9
         | 9 => 0xc54f93c5f0189780b740fb7
         | 10 => 0xf047cd332876eb38d92ae
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x47feecf46e7df2e1fb274de912cf3b5a9912d8a6
         | 1 => 0xb26e415adac54d279031402512aa308bab606f
         | 2 => 0x16bed22cc9ebda9ac67bb016cfb9da40bdfd1
         | 3 => 0x2895a948b4d1f3d6e211655de53870076b0
         | 4 => 0x418545354e1915a4468526fe16b240a4f
         | 5 => 0x61be6465e59eab7da075f6f8870d34a
         | 6 => 0x88cd4e4640615316cbc4da9fdab28
         | 7 => 0xb5c32f1fe9275d84409bbb66688
         | 8 => 0xe769955b70c4262b78b6c14a7
         | 9 => 0x11c6f53c07465857ea05da3a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xae73acbb5b9939b2e4bc615ca911e465e35ebf3d
         | 1 => 0x1746f9917fca90ba087cc62abb636192dcf30b2
         | 2 => 0x2ad0e9f2f762aa0b8fee678cefbd09032dbb8
         | 3 => 0x46c11562fbd238c36ca4d5089fd249f9d8d
         | 4 => 0x6ba8d47ffc7656f03bde43fdc3772aa7b
         | 5 => 0x995168ac19c067d8d86d2326724801c
         | 6 => 0xced8bf6297803d37f2b75658d60f0
         | 7 => 0x10ae93d2e6aeba62d62181980a29
         | 8 => 0x14bf30a693c0ff130fd3233327
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x16a84fde52a8350af7515556d03190bf21fad9af3
         | 1 => 0x2b93451d0c3070d0fd0ff29b79b26da597b438f
         | 2 => 0x4a54d9ae933adc0cf57c6b75304de3f4a7a27
         | 3 => 0x73f853b2d6d251ef742eee982d0c706e085
         | 4 => 0xa8ab378304c62b7cf518d7cbe643a2f2b
         | 5 => 0xe7ba734b6bd785c66ea64f9c6861553
         | 6 => 0x12fc4c7b8d4e9eba3c8957eabede82
         | 7 => 0x17efedbb2b13430728d42edf7133
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2ad034ba6b2e2953b0acd60d974695a0a8899306a
         | 1 => 0x4c18f62b5b96cb4b6b05471b35d7bc2a97b90f2
         | 2 => 0x7a6a55931639f929084aea67d6dfc5bfb5ae1
         | 3 => 0xb67b953bd4bcd360749277d8e1652cca194
         | 4 => 0xfff674114698bf22ae9fc68698079b2fe
         | 5 => 0x15590d2402ae73de62a3bb438e3afa95
         | 6 => 0x1b5535f8aae6d099b197c77280e2c2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x4bcf9864ad667bfb915fcfd1379ddc0578cd6d594
         | 1 => 0x7e9891791ebaaa7a21a835c7d15eac9ff398edf
         | 2 => 0xc2354dd18e0ff68ef5fb6350627e54b3dd7bb
         | 3 => 0x116df3c3aebb0402eb6dba56098f41fd1784
         | 4 => 0x17b960520e9461767c71ed8d02fcdf4f53
         | 5 => 0x1ee5711e590faf02ee318a62ff34c9a7
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x948747a8179f52c372e17c5b41122f67822
         | 3 => 0x12371f551860521a85febd6c77d631065c6
         | 4 => 0xaf95a11d3adf2091a8ffc4bcde6299ce8
         | 5 => 0x37bbcf7474871bd31e054781c3f85481
         | 6 => 0xb881c2fa4a3718ef8c4b5abaa72157
         | 7 => 0x1bff56667c57f22f190503dfcd35d
         | 8 => 0x36ecd9fca035fd29e065ea83b2d
         | 9 => 0x5cdbb650862e0e4a9f624ae05
         | 10 => 0x8d0ed07273bd7021cfd033b
         | 11 => 0xc5f0cbf261586a4fc8668
         | 12 => 0x1058026913ee8a539dbd
         | 13 => 0x149a0d2c9cc18c0093
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xd3151355111c8b1bacc06aa274e0cc8c6c3ad49
         | 1 => 0x348adc2f149a1931c939b31695685d7013b74b0
         | 2 => 0x19a406fb0416863d249440b7a6297e855b8d7f
         | 3 => 0x636e2a10b921fca0350e425ac050cdcb307b
         | 4 => 0x11279ebd183e5144588da1f7c81393910ed
         | 5 => 0x25e9dca7844075e403445b0cf5fd91e3d
         | 6 => 0x46f15b755e6bf8f62ac37c495f36967
         | 7 => 0x750c5331268d15457c806b8d6801b
         | 8 => 0xaf893c788c03b6b0050581413a6
         | 9 => 0xf4aece9bd1b416014ccb78b70
         | 10 => 0x14238a12251cecfccd442191
         | 11 => 0x195b8151547e832f104ab5
         | 12 => 0x1ecd4086a212d483f8b1
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xa9a34588fec101513d3132fc8f37b12849cdb6d8e
         | 1 => 0x378e491cd29c33603a553195dae1b1bb0de4a6b3
         | 2 => 0xb377b4384cb4845eca671549edf0d3b490f2e3
         | 3 => 0x1b49cdecfb6ed5c5deb57234f525dcdcc6f87
         | 4 => 0x3732b38c232dd2b6325fad65039923836d1
         | 5 => 0x61966ea5d31c3bebb8a5da348c9524649
         | 6 => 0x9b7cdf3e666476a9982d27e4a7852c5
         | 7 => 0xe447bd88a3d4ee7a89fb4f5bc0839
         | 8 => 0x13a1b5f6f3b8962ba8035cf49308
         | 9 => 0x19a63fc762b0089461c2b703c0
         | 10 => 0x20247a0e461e7dba2b1e42d2
         | 11 => 0x26ef61dfd46ce8a7536670
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x45ac6801e3941b506916e7e140d101ecb9a221fde7
         | 1 => 0xdc26b7a53b0c3c994784707e4df77bfa2dd02e61
         | 2 => 0x20e0efdd4144d91714e1c48e74d928fd3c93ff5
         | 3 => 0x41a9fc330d06b03fb284877d746f9e9bf43df
         | 4 => 0x735f031513ec46e8009edee61ade44da084
         | 5 => 0xb7ae7a553d6a33900d2b7beb8206a6d5e
         | 6 => 0x10e68ed7b0deae2fb952fac15be13388
         | 7 => 0x175c8eaddca776f4bc9ea6390b3082
         | 8 => 0x1eafd4e4ae23d5317ca7295e2390
         | 9 => 0x26ab2d9507ce4cb2a8a1abbb0d
         | 10 => 0x2f17e95321e0b8b0fbc27a2b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xe1942533400ac5014396491649a4f677a110ab8201
         | 1 => 0x22f16e2c798e70c64e587aef422a724fff09062cb
         | 2 => 0x4746dce77a5ad09c7dffd8c01c099f3e3d58f41
         | 3 => 0x7f31707709395c1c16a7f5041a382b3c35da3
         | 4 => 0xcd5d7483a942e960bc975ce86a936922cdd
         | 5 => 0x1326534679add06aa6bac4122003613255
         | 6 => 0x1acdf3c461be0189b321f4e2644b4738
         | 7 => 0x239dfc2b3f234240b870093212c2b1
         | 8 => 0x2d599fd91ff821679cbf6093855a
         | 9 => 0x37bece09429674b2ed09ec7228
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2229d0f5b183ec954cadf2e935fe62ef19be2615823
         | 1 => 0x48f0c8d6caac924c0f7738aed8e8fafd8391ec43c
         | 2 => 0x862e3041d204ce14b077eef9955f7747204980c
         | 3 => 0xddc24bd170df9ce21f9fbb8670c3d4772b62d
         | 4 => 0x151767c818a2d4fa3a207844484f51673a9c
         | 5 => 0x1e0a0d9d5e7c40b1c91f7b7ae12de3c4cc
         | 6 => 0x2887e0778fb577770f160e23401905f6
         | 7 => 0x344dfeb3e738da60eea33b1db2a8e9
         | 8 => 0x410e147a2d2241334575920743d9
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x46ff11f9f08e50fe74aa98dbf5ed14ea0420fd76f6d
         | 1 => 0x888db6e524ddeedda1a920f57b6276faa3599eb09
         | 2 => 0xe8f5a516fc754c7e0743e43177fa47079526377
         | 3 => 0x16b7ecb01500cf7908c20f4815fb28a9b46ee3
         | 4 => 0x210b9f5f52bf07cb1215959f8526b83f6594
         | 5 => 0x2d677a941312293ef0abe7732c8a4d6d1a
         | 6 => 0x3b865d309413745ff97e27441f48fdd9
         | 7 => 0x4b0e5131c7cb14738d06b25304aaf4
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x862927aad8f113a1dabf899a4ff0ca81783144bc88d
         | 1 => 0xee7bb6ad00a4e09c2f32b86cfcdda1b563f1e5838
         | 2 => 0x17fadc77e5a127712d72440d95597e44762aebaa
         | 3 => 0x23c0072a3e1fbb26d60f76f5b7a44d792dff13
         | 4 => 0x32267c5cf2f0b051e704c531949076f3b433
         | 5 => 0x42edad3cd925eff8a0089afd34176ff55d
         | 6 => 0x55b30ff531fcbf25efc1bfc7a53f0a23
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xed933fa8b12729526915aa656b13abfa4a23668a8a4
         | 1 => 0x18cc34283a1e97977b00cad2d7e6dc265c69ea6ff4
         | 2 => 0x260b9f058fe6b2a985bf49a30c2501cf4b151387
         | 3 => 0x36a2e77956a90aa7012a81d14e9d6682869063
         | 4 => 0x4a5fff9df1b2fa3facfb5b7f8d980f66cff3
         | 5 => 0x60de347fd32af56bd9269c4c2167462d8d
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1d28396d8645c5a880be1fa4681f19a202760a
         | 3 => 0x3935c4018b7974c33e4bf1a0f329a9350ac09
         | 4 => 0x227772cf810bb295214db12661ca14648444
         | 5 => 0xaf0bbfda00f938af4d9b774471dfbcc0cf
         | 6 => 0x2437f2db85baa25feb48d1ec37462d4b5
         | 7 => 0x57ef52ef02d329ac404aff6d1e49a89
         | 8 => 0xac8316baa400460110fd69c041045
         | 9 => 0x123a83932355bea57d7918500a95
         | 10 => 0x1bb0cf01d30c2061a9fb56af0c
         | 11 => 0x26db824438df5ede0e302871
         | 12 => 0x3355cff5f3148860e55891
         | 13 => 0x40b5b3dcd5d64398778b
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x296fe7aaee5c6d592bb9885f193738499174e7a97b
         | 1 => 0xa50679846237e613c647b8bbea0565f9eedeb856f
         | 2 => 0x5087e7eabd8ba7fc181b150578f719180fe9f607
         | 3 => 0x1384941577204a68160d2c175952a3194472bb9
         | 4 => 0x35e11b9bd6360a2df73ec25c173787e59e27b
         | 5 => 0x77143d462417f48b469406060db253096cb
         | 6 => 0xded1d8c6b4b294347144fbb7b62569a41
         | 7 => 0x16fa1e29ec183fd3b20bca3b8089031a
         | 8 => 0x22756f9e1d9c219ade01787ac88fa2
         | 9 => 0x300873f91542e2a7420a459620bb
         | 10 => 0x3f413c7a7d73aedadc3acdae17
         | 11 => 0x4fa58fe799b616ea5d6c0035
         | 12 => 0x60bf6c08b4f92666dcf509
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x214cbfb726239a857907157eb04dee885dec4f346336
         | 1 => 0xae7c8afc212f039971a2d6c9314df6deac3f4c4a01
         | 2 => 0x233a9ce280a88211135ad4e25af790b85b9c6da35
         | 3 => 0x55b4db8ad0750d6d93b426136c82b1a81d87731
         | 4 => 0xad5dc7a9eb0c32d417d4b3c802b00fb1b9c17
         | 5 => 0x13281a443f278f9c573af832e9ff4426b5ed
         | 6 => 0x1e85d840fa6d31bde72599c84df47a870b
         | 7 => 0x2cd008592a8592f4eda5ac8adbac5c53
         | 8 => 0x3da94d85fb0083d6e262c32839713f
         | 9 => 0x5090249e925401c6aec8627db719
         | 10 => 0x64f542dda84ea074029e0f6be5
         | 11 => 0x7a4b475fef9a3835740252bf
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xdad3b770f11f5241190e75ef94a26a4a02deedbdb2b5
         | 1 => 0x2b3709e707b8e2328a0bacecfa684f786a6b90a26c7
         | 2 => 0x6743ab869b835695a8ac26200816658304869bb9e
         | 3 => 0xce3cc2487a26801d232641585d6264dc9bcff6f
         | 4 => 0x16a5c4a725c3adbd8773bb82405cee7e45483f
         | 5 => 0x240ea97d99e00bb0d88a7c39cd219d5962a6
         | 6 => 0x35152ee7c216a5c6ddcded598c1f786b56
         | 7 => 0x4960559ccfe0cc422945f30ffbf2de28
         | 8 => 0x60628fe734b3b4e2c8d852e54f20e1
         | 9 => 0x7974c441c33f4e3c78500a3c777d
         | 10 => 0x93eb2fb934ba25b3e526bac5a2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2c47c81aa32124c394cee551964a2f627f0812c9319ff
         | 1 => 0x6dbf7aff78441c9dadc597611f824792ad15c5a1401
         | 2 => 0xdfdd85ddac095818e4221c5ede1153b70ad0802cf
         | 3 => 0x18f7d6f398b8e98166724d7d9e7dc2b46d7f7f37
         | 4 => 0x28504d6f9dea7d6b3fdb03d020f10b02c7c65e
         | 5 => 0x3c258bcc06f2a633b93d64bec16f98245365
         | 6 => 0x5430a31242111b298c949e6b85cd2cc97b
         | 7 => 0x6fdecbe3139130e8dc66d92b4bcfa01a
         | 8 => 0x8e7111a55ab074868ec05f08984976
         | 9 => 0xaf17f396b89f6ba758b99880947a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6b4c80394bb2edb2dcdcd8af94ef9654d078478545788
         | 1 => 0xe51712292d77bfac34f796851af9782c3b587ceb8b9
         | 2 => 0x1a56f2e8da2be97da0893522901cc3e6708b8922c7
         | 3 => 0x2b881cef811c911b7d7dd54ae83e0a7bd4fbc510
         | 4 => 0x423ebf677414dfa6faeae536f1e3dbe7b90c23
         | 5 => 0x5e5986ccaea3a8b743959ff8de52392b6b8a
         | 6 => 0x7f4d9d1e4d8bc8600715718314b5741b0c
         | 7 => 0xa448f4feb9f99346c1e417ff1f78f757
         | 8 => 0xcc558b575bea1f4a7248e7b36573d1
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xdefbb9a0e6630ebfbb88d677b768761265970a0997b88
         | 1 => 0x1ace2eb90fb227043de5756e22700a4e44dc214aca32
         | 2 => 0x2dbaef6a227691102eb9982be89c52f86ca9c1ec9a
         | 3 => 0x475ae7f0f2c67f6e15961c2c3e92ff859df4574e
         | 4 => 0x67ca8ddcc191c0a6a4dfdd8011fd721e44cf9d
         | 5 => 0x8e9c148bdafacecf0ba47c992b0efd7e4364
         | 6 => 0xbaf66143c3e12d30afb15f78f924e57d7b
         | 7 => 0xebbee89a560673bd2da488c0ef68a22a
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1a55eae51affbf20f12f752830a932d2078ff0b985a4f5
         | 1 => 0x2ed0797ec44f91fdc7c19bb631fa67fc5fe3470cdb43
         | 2 => 0x4b51204c8b8ccd2168cc894a6b44c8acf055dc51e5
         | 3 => 0x7049334f0f8c90b02fa1dac155c8cf449ced7386
         | 4 => 0x9d842350f2deedb002ee2ceb42019b5e1aa3d5
         | 5 => 0xd23734035151287a394ce792f11ec9cdf9c7
         | 6 => 0x10d2ceba3d9995205be9ebca2078a941616
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2ea2cd767d7fd5887a0d0f0b44e5e61f11aa42f61ef717
         | 1 => 0x4de28fa156a9de897e87a8a7d317db5be63170bac5c3
         | 2 => 0x777ea13561823a3de9061487de4f3ee91bd7f142de
         | 3 => 0xab9b04bc68e246b3c585c28981780a2231b151b6
         | 4 => 0xe99a8edc6c25672a9bcdae7bcb073c8faf379e
         | 5 => 0x13040ffc02ba5b6f79768f3c29a18d1ac0b6c
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5b96d409c87bb7910988f9bdc54debdcdb5a916a
         | 3 => 0xb3b5eca421ddffefd4bf63034d9911c5443a3e2
         | 4 => 0x6c44eebef0948cb4d75e13ef605a5af7e6bf8c
         | 5 => 0x225e050c7e2e075ed6dd7769f9acd87c34c03
         | 6 => 0x71c69dfe599f4e0c10938a56bea5bad2a41
         | 7 => 0x1143d3c82bcfb090dacdbae2af513a5178
         | 8 => 0x21def759dfc2bb31f9b1a366cf749249
         | 9 => 0x3943a1730cb0ff7b3a5f9f3fdf79ae
         | 10 => 0x56fd37f6eb4fa3d5c4a3a7e5e802
         | 11 => 0x7a11bd11a87480c5c6eeed6623
         | 12 => 0xa1447c45d8d7e06c39bab872
         | 13 => 0xcb485f989f30adeafd0b7c
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x8229c815d65c8ca4e0cf82951da91b8cf305b4bf49bc
         | 1 => 0x206624ee0a7ac881cdbb044af64941046541825c6bdc
         | 2 => 0xfcf81f88c1e40e87bc1c29420af839f43f38590030
         | 3 => 0x3d4fd5b6cfa2e16c154e90582a00c89d87126497f
         | 4 => 0xa941155006a1680b312a6600074555a6536bcc5
         | 5 => 0x17612edf5a1cf46ce30e9c198b6d2a82f892e8
         | 6 => 0x2bbf856e666acb9297f8f2cd4cb2d7cdee89
         | 7 => 0x482e511ac7d442e45072eb9b0c0c28201a
         | 8 => 0x6c40205a70260716927e0aa2d120c54c
         | 9 => 0x96e4d19be4b4526ba7078dadff281f
         | 10 => 0xc6b67042948122b38fcc47ab4d9d
         | 11 => 0xfa34faaa6d276c99e6e30b4a58
         | 12 => 0x12fedad2a9831022706a5ad7d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x689a4a62b150e226f7c84030e3edbc99d9215149ea02d6
         | 1 => 0x2241c00ab4f43f6bdc77fdcc93d5c47c7b1e9df6c4927
         | 2 => 0x6eaa4d0f13816c44066557a4db22b011f1df6ade708
         | 3 => 0x10d3c09bf6fdad283f9f0f918c82b37b8a27d28e20
         | 4 => 0x2209c7160546ffc26e98350285a2417f6bb09b41
         | 5 => 0x3c2dd300789028de56ef1b562a8140ce0a8a18
         | 6 => 0x5fe2b09dc9226721ae206c451d4a9cf04959
         | 7 => 0x8cc6cfe1690f6836fd7a18184d133711c9
         | 8 => 0xc1b4dd7c88d63610283e7d1057654f32
         | 9 => 0xfd15f221288dd90c4555566a25b9f3
         | 10 => 0x13d27da66103b74fb56cf987688a1
         | 11 => 0x1802e659f748dbb8639580babe9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2af64c3f996b7da8012d963beb902c73bd0a39562ccacc6
         | 1 => 0x87c05ff0cca075860f98c99645e9edef0015329614b5c
         | 2 => 0x1446391cb7f33f02f080989812042a2bf88b318a26b4
         | 3 => 0x287deb0e55e46113b480535f73592cc1aab381c73a
         | 4 => 0x472527908fadd6f8f91ad1ee0b1327d306ede687
         | 5 => 0x714578964fdfb6bf07ef1ea04a26c04be6c581
         | 6 => 0xa6c1aab9dc4ec15a50ef1784f232625f947f
         | 7 => 0xe68222dd905d4ab100ea926b5b1df6189a
         | 8 => 0x12eca254b51735339f2f705622494a209
         | 9 => 0x17d8cb1f76aec264c5afaf116843d25
         | 10 => 0x1d0ae227464d812a784dffdc6906f
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x8b19021d7e94746829cb9ff093b50ee1b09fb209544a2eb
         | 1 => 0x158c1386eec9be335ac11c18d87f304f5fdc5a2a61df31
         | 2 => 0x2bf3e48c80f55382246935291df6d3cf289bcbb76e3f
         | 3 => 0x4e6f4f3eb206cecc4828e54c496ed5fabcef587f49
         | 4 => 0x7ea46a000d5c4effd6837a3d674bfce3c885dfe9
         | 5 => 0xbcf271278cc3e2d5a57782940e1479e6d47fb0
         | 6 => 0x1087a8a81cc997a76502c7b8c45bd4725e65b
         | 7 => 0x15f6f9043ff8f7a5eea74b9aaa1ed0660a5
         | 8 => 0x1bf798f5450fcea53c6ab72403c25888f
         | 9 => 0x2260c95e93950a828a156bc24eb5e49
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1510f482ef043a7a6c90cae3bc932afbd17bb3a52ff13057
         | 1 => 0x2cfa72c75d359ed362eb99d9debf3af45ecffd165102fa
         | 2 => 0x52be3328b077f6289f4b9ad865f12efeb84ee3151947
         | 3 => 0x88c03d3e6637396905f350bad06b1352af243f0ed6
         | 4 => 0xd01abb3da5959a8f5cc05f42963abaac824fb72b
         | 5 => 0x12864f9c46dd32a9b3ba6bdbae877f0b23d8d22
         | 6 => 0x18feac80073c950e8406c8fbc1d68bdf755c4
         | 7 => 0x2041833cfe9300cae3569ffb12f1dd8f028
         | 8 => 0x281e84e512b42f68f570db6b632e12f9e
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x2bc7752b268fd2a59c482d7fad13f7971e8c0ddc771b9e88
         | 1 => 0x5434aa062c9c735f01d01ba460a9fb72dae22f350cb414
         | 2 => 0x8fa829072e869af83502ac520dda443e0156d2f41b05
         | 3 => 0xe0280e4c285858d8ac1bd4ce1fde5ae6788872f2ba
         | 4 => 0x1460dc236fa6666b57d079009264c91ce2ca723a7
         | 5 => 0x1c0004de72ea6b9ae97914a9c67436c5c8d2e30
         | 6 => 0x24b5597c00c401def72492c4f45b037948367
         | 7 => 0x2e495e9ea888c38e96836a39b307fec5275
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x52bac5afabd9a9060465320ee1d7991bddbb45e8d8cc83b4
         | 1 => 0x930fde890dd05c7e2ff31a756319e41d2594ffe5e6f63e
         | 2 => 0xec99f2d01be69950cb669653fb3c1ae5b24f7dbd8877
         | 3 => 0x160bd0c6d44a284f1aee73eb1803a3185072493bbe4
         | 4 => 0x1eed408c4e6f8bcb17d23e99cf34c34cc359fc0b0
         | 5 => 0x29461f324e20383c4ee263899d07643f3c56688
         | 6 => 0x34d9a7979b862bea6c8c1998c162704c83c35
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x92803cbf9eaf2e1889d43c9d911765c8075480ddd4f2d6b2
         | 1 => 0xf4aafd8ec9caa7acfd56f0e8546b81cc47cc67393e7ddb
         | 2 => 0x177620dee0106022de2c9aa5e0373a6d74b908cf0d901
         | 3 => 0x21b168d08f3f45f26247a92f95823797247737f9984
         | 4 => 0x2dddaada839cc2b5b5073ee896ebb967840ecfd28
         | 5 => 0x3bbccd5aa71008c0699a8953d846e8386672bdf
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x11f9b929ba30d395226cd5359a90846528f1be13301
         | 3 => 0x2348bf9dbc9698bc56b7236b5afa6f61f564bee3be
         | 4 => 0x15424fc9e5f056e0b625e4e83f6ed8877350c7480
         | 5 => 0x6bf6a7d84a23bd071a3158fb1d6534e58349e7b
         | 6 => 0x1655eb8191ce5a2c12156d6aeb28c39a1e21de
         | 7 => 0x36376ee21ea687d39a20c0dd5f320bc949fc
         | 8 => 0x6a5504baca35289f72f5a2982f7ac80530
         | 9 => 0xb3b5c9dfc1abe1c7754ee8ec53723954
         | 10 => 0x110e539ac6b25a465d8fb63747729c9
         | 11 => 0x17ecd1163b147e206c356ca428727
         | 12 => 0x1f987497f50d95ed889d7869de7
         | 13 => 0x27cfc4325f615f4ef0e936956
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x198bf1c0ede0f68822b33dea9887443e648476da519a2fd
         | 1 => 0x65c4c07f6cada379f31177e7e689f04b7134827d2aac4d
         | 2 => 0x31abd9cb0d3629f519c65010846903dc49bec28c5a3ba
         | 3 => 0xc09cf35552cfb4e33852214c7b7c6608bddf188419b
         | 4 => 0x213a6a7cfa3fd76e1f955388ae2a52d9f8216219a5
         | 5 => 0x496cd9c9fb442fd77f744c2b396b316484393a3a
         | 6 => 0x895c92ee0c5441f25b0fbcde01c80dd608b0df
         | 7 => 0xe292ac4b6ed4e74f2254a3969a637fa3d214
         | 8 => 0x153b05309f25f2d067af43b732ad01999d9
         | 9 => 0x1d95882ccc3dd8feb5389139ce9e61a9d
         | 10 => 0x26f22448ce6feec5b0e9973833b7ce8
         | 11 => 0x31054bc8d2eee86b06ef80c6eb47c
         | 12 => 0x3b862878aec2d2ca3917d78265d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1489397941f62123b7594936d702221ff92e7396585427eca
         | 1 => 0x6b9f4e4196bdf41d272f5608082ffe63edd4731c4b4406a
         | 2 => 0x15ba8a269c32c095d3c23684b82bbe345d99dde8d53f93
         | 3 => 0x34db5620b34589dadeac80b18d4d9ffe3a8528bc0edc
         | 4 => 0x6ae6823ebc7f28cc32a9bf044fb7c2b9ba15c6832f
         | 5 => 0xbcf4e03f6e2f6e68785ddbb40c45be8790e998f0
         | 6 => 0x12cfe85bbe22bf8b8d3a3e19cc5331964646c9f
         | 7 => 0x1b9c8e85cc773bfe63ddc78210a64ddcafde6
         | 8 => 0x25fb328b8990a4f7ccc9785cd612907d5bc
         | 9 => 0x319b943167f1a965eb7e6b0141afd8780
         | 10 => 0x3e251548adea021dd92d6f7f0558f64
         | 11 => 0x4b4068df1590ebb560cb1c97cc9c0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x86f7b3d3022d0109b5b2e5280c7abd22ed477eedf52beacca
         | 1 => 0x1aa78d1993fb5abf454509b5e64871bf875d8c7d9ef78cb1
         | 2 => 0x3fafd7acd6fd7bd56cdaa053f817d02d27f6555e8d9c50
         | 3 => 0x7f2cdbbe25eaf6114c0871db233d7daff93def1fa8d3
         | 4 => 0xdf6774550612a4d9ec37265705842fc4b9c34ecc46
         | 5 => 0x163999d5c75538ffb1822ca8d2373affc41463e7e
         | 6 => 0x20b5e3179ced5e4c962ea9394a7b66818f629b8
         | 7 => 0x2d33d99761397a5fb3b7ca322072be2ba7ea3
         | 8 => 0x3b5bafea24aa0b2afce9a55d475d86b74bd
         | 9 => 0x4ac5fb03855e19d02c109f85c9eb24734
         | 10 => 0x5b0898da603aae55da194c5390b2a39
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1b4fbc3e5308446cc566e678ba7610ce7cd56ea324ae555ea0
         | 1 => 0x43b00282f87bc7bfac476851dc0b465435273b2668b79809
         | 2 => 0x8a0d8cc50aabd9656a0d7e01270e0502a8e6b4b6a025bc
         | 3 => 0xf6504f62495a6ab39d630cb2c2d6b90fe9e4cc2ef9f7
         | 4 => 0x18d9d2ca05e3c74cd2db412fe108ff4c241dbd07bd4
         | 5 => 0x251145a32e345062d39fea36fccb69fe4e71ec2fa
         | 6 => 0x33dee56abd1875d0276ba442ae2d987b5c49458
         | 7 => 0x44e78261a646583b4210e8b50ad4952059f05
         | 8 => 0x57b4d17444f6adcff73da2cedecfec89666
         | 9 => 0x6bc681914694b7e72daa47ca31ceecf66
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x422d991859aebf6da420852baaf5012769dbecc7386829ad2d
         | 1 => 0x8d482554e3cc714dc95ede2a9859de2fc5b41c5879604032
         | 2 => 0x103dce7e72c1d9d09676fccfc72c2ac3772ac78da2c02bf
         | 3 => 0x1ad64a0eb74b7581ce146549839304e08589196219bf7
         | 4 => 0x28d491b3ee8d5d64450f0b13b7f9815a8a72511923c
         | 5 => 0x3a233826c4f445d2b2090fe9461939fd4e79c3a4d
         | 6 => 0x4e6bc1fdc6ae4b8447baefa813f3cee5e111574
         | 7 => 0x652be74631a8737ce53feb892e54182f339ce
         | 8 => 0x7dcb64ce2fa6e33e8fd9d2f28e78f64770d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x898544b10c5f150b8c32990d547ed1d681bc64a20a6fb37b2e
         | 1 => 0x10879a01a1095fd73068b958dee698d5300b2e6a1ed198963
         | 2 => 0x1c31e5d19b70ffe46551ab21a07f1e3c9c9488247b39302
         | 3 => 0x2bfc0d75a00b2948e771e756376fc04d4849516725568
         | 4 => 0x3ff694cef66a8b7a581e944e41aeb3e03c5f659c2ec
         | 5 => 0x57dcafd7d66ea52a65da4c1a97bf9396c38ba6555
         | 6 => 0x73277aeac3b7a4bbd09165d5052161c75c11014
         | 7 => 0x9127e87c23630f44055b9ca198077d82233b3
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x103da74ca0d659789962788c9f1a4682bd3798c4d7d16248cf9
         | 1 => 0x1cdd972711c9b16f070b8ff40c2aaadc2c6e299de1a521824
         | 2 => 0x2e6e6a1ef8ec9c5f101ce2e9b7d7c14aae29f7879b6c753
         | 3 => 0x4534d07ef1762123425e6de6a0b3e4090d150090f2494
         | 4 => 0x610f0be4bcd9117bc13def77bd06e524e01a2c4720a
         | 5 => 0x817ec6c67390ac8ea952d0acdc68e3e9585f1c669
         | 6 => 0xa5c4034a54a6421ca0e574c2bb9373586f7c590
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x1cc1e8713e191bc530e6d83a0d8c29d22d9c806341004114031
         | 1 => 0x3004ce834570002b2787a110791cd7538c966a57010457d16
         | 2 => 0x49a84770e02146074ba20be14dcd3896f9774f765182076
         | 3 => 0x69c0f015f5628edfaed41674732eb54d534f12d5b900f
         | 4 => 0x8fec326ed1ff2d5551dfe8e28644058ed49ea6ea999
         | 5 => 0xbb657bf1d5a703974b8388aee789635b88c336eb0
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x385f279f8a8b0971d71c79839f8934566a1396b1500d8
         | 3 => 0x6f05890aaece9cdde3a99488957c2cab0c8d10aeb7fa
         | 4 => 0x42b9380255035a8f4f90de96367fe0328e28b1a7916
         | 5 => 0x15149f672b2e523a498fa7f8cd29fc336f607f7a2a
         | 6 => 0x456a5845226f80e08a437b46af199a27314424f8
         | 7 => 0xa7991ee91166721edd4c62fcde39b74f75ba25
         | 8 => 0x1471c0cc312c7bc7c60d6c3e74c8283f397f8
         | 9 => 0x2267f00b8c182e65c91b4212a29e5326519
         | 10 => 0x340dac3d1716c4c688f088a09443ef47d
         | 11 => 0x48c7eee8c85ba0d7b93887a90d798f3
         | 12 => 0x5fd71877e3d30848c339aaf250ff1
         | 13 => 0x787480db582255f01eebd472170
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x4ff63cf72c5e2e31bd4eee4d22886a92fa5d58325029b95b5
         | 1 => 0x13ff018238687aeca6a22890525d0d5965f9cf62557a5ce9b
         | 2 => 0x9c0f3954b3b85099519964f1a2b7385f94c28df6e87ef2c
         | 3 => 0x25a60a9d37193df1da458332f8169265d42c29ecca8179
         | 4 => 0x676b50ad2489d5e5cc78a407d4ef31e52567052f841f
         | 5 => 0xe37b34b5b8162c2675d311c17a8ee2e12ee4426022
         | 6 => 0x1a7b503c5c0cc6e5d51c1ca85f69d85c217138cc7
         | 7 => 0x2b81195d420e51be0e2e28309a78ce0784a1c0b
         | 8 => 0x40fc2f12c15db4562fc1dafbe0976f109da78
         | 9 => 0x5a41be1cef848b6033d570b0d1ee39f6ad5
         | 10 => 0x76778475a82a7bf2a38541e9d9523db9c
         | 11 => 0x94b7268523f9b6351bd9d17f404a93c
         | 12 => 0xb424e2bb0717a11a1fc83d2c39f8c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x40939314ca99999141046bbadf23b7bf604fa068b9aeac64a59
         | 1 => 0x15211a9494ffa09f55d954cfcc4f5b75c5914a2ce9b5dc922e
         | 2 => 0x43f7aca01d241e8487808da14d2e56eb551ad1930c10a6bd
         | 3 => 0xa48c59fe35d6bdf03103838b0cbfd508ac3f28c2622bdd
         | 4 => 0x14b4b68d8f2adf87db5cb2e7e5e4ee34c2bda6d584446
         | 5 => 0x24728ae29e1ec521ef1bb9609b0572b7815e8d52488
         | 6 => 0x39d5baa1e937ecb4d34814aef9834d2fc8f85f16d
         | 7 => 0x5496645c9aa852be694c9b48169962e903eed31
         | 8 => 0x73fad9feb8133735ce0d70c51c76bfdae3131
         | 9 => 0x9709e0b2346effc3ee240f85bd7bde9bbe9
         | 10 => 0xbcb489de9e66046fa46dea162877f40d7
         | 11 => 0xe3f2e39ea1d30b5991c6e4bfd7bf849
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1a815ab4118bc5ff104217bf30d4e9ddaf533e41c33270f39d3d
         | 1 => 0x53758f5e8fb74b598283f7232622d4ec26f264b7675a574241
         | 2 => 0xc681b37ac33dd5d9f1d21b6e996aa611f4d8ce8c16cde292
         | 3 => 0x18a9d68379ab059f87d412acab222d0631c981519dcbfb7
         | 4 => 0x2b252a3d12b5c92729e8b4b728e3bf465c9e1e5ea7f26
         | 5 => 0x446999797e949135a45a29f0be4bcfe62a3c1df6ec7
         | 6 => 0x64554e02a6ec10bbd70795d19d0f6206603d311ea
         | 7 => 0x8a335b8b65d00eb6c144b6372b6fb89940aa0b1
         | 8 => 0xb4f0cd39aa5ccb26fea3965b2f36a70d59885
         | 9 => 0xe34fc30a506ad4a54c7326940954e7959cf
         | 10 => 0x1140e09f753895ada15d22d12c8fff5a3f
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x559b0ffb27d2a868ed90e2b6e5128dc497dc67b7b56ac8da40be
         | 1 => 0xd34dcc8dd93c2df4ae26e6b4fb5d97e5caebf8eb1b18861527
         | 2 => 0x1ad10544233947bba1672ec3ab752364ccd1227a4e2486827
         | 3 => 0x2fa4e683f9b6790e1bf6bd4207d81279cb68f68eb712a51
         | 4 => 0x4c9c5431ec3c78d0b242cd9babecdbc194ce28c584bb3
         | 5 => 0x71dcd64312fd6eb679be1433503e3e34d07ad503252
         | 6 => 0x9ecf12a023b5e899255fa36c37640e83d5b64c03c
         | 7 => 0xd251d1217f48eba3884fa2b11e984a03efefddf
         | 8 => 0x10af6cd8231401bfbe9a41ec2ee02717203f0b
         | 9 => 0x14736673bb82c117c4e7240cfc5ecbb33db9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xcee4d80c4c008abc1ba5b050c10501a39ab366c753cc04a2d29a
         | 1 => 0x1b7df6ddf259059cf766a71000a53bf733742c8e7f1339e7a2d
         | 2 => 0x325a7124e1ff5e8d9a07416510904714d82bea488df02ffdb
         | 3 => 0x52df35b57892a953aef0186f5a15d4c504edf102452c268
         | 4 => 0x7d9ebc722703474435a5e48f5e0627c9ca7d567140f99
         | 5 => 0xb24378558b6a07d474acde07f51faf87e648a4be157
         | 6 => 0xefb561ff8596c6683287925203a79b49cc6c7c0da
         | 7 => 0x1345d23dce7801c139849b2de945765099005cbc
         | 8 => 0x17e66fba9dfbe6499b46a8a0c96135777e26c1
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1acdfe006581afd8b900f7cf77134f75928bc4514ccf76b567319
         | 1 => 0x33573e17b863b3083fd0209698772281d3936da45e4b7a6a6c7
         | 2 => 0x573867b37e427ab4b6a1121f7cca259000fdedfe0b1bb68d3
         | 3 => 0x878d7e5df83f3425f14dffd8ccf188513f2bb8a67cc9b2d
         | 4 => 0xc4702c304c69de47c89b44e3d3707001b814713c71066
         | 5 => 0x10cf8444e7c745e7be5e191080acfc6ee7e8d8eef0a6
         | 6 => 0x15f7a3f6f3d33536385ca4cd4402215ff98890e660
         | 7 => 0x1b9d7fe6b9234d77869762ae07fb140865bb004f
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x32882f8c1c563474a6580d4e15eb50b45170cd17d66a02ef15c3e
         | 1 => 0x59757bf12697666b5c4650184c9a8d6e0ea76748fb7f053cd80
         | 2 => 0x8f5898963ad095bb8d0ea73a081a78c51238daaca6d426d10
         | 3 => 0xd4e4ee974309f0cbd61fa71c0dae4beb21d17be4b27acc8
         | 4 => 0x12996aa80bf028fa5bb98696e38aab6d048396beea9a39
         | 5 => 0x18bd4b9c9d01b3fc4edb157c20d84023c57867dd5e59
         | 6 => 0x1f946630b646157677548d94fb4d7ca4b4ec33d523
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x59485002ddd92cb8143ab847109f904958d8d7c2190c5a447c2a1
         | 1 => 0x9483e85902ded59dc7cef817f54374a6cd8b833bd0428692f68
         | 2 => 0xe2fa8abc99896eea67e213caec9213ccdeb361b4e236dabd4
         | 3 => 0x144c6767db09cf1540878c12bf68b18ab136cdd2c57671c6
         | 4 => 0x1b89a78c058c4dc33f7f509cbff61f61743e8f8cdf6a04
         | 5 => 0x23c06c84208b7588851026405bf0ce08a5c6edeba0f7
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xaa5e27d065d9bb78be9d6b36211b785e07b509e080efa0b
         | 3 => 0x1523b4cbee94ed5a05c7bad4451374e34fd850cdd70eef4
         | 4 => 0xc89d91bcb7d75b723e64f44d2f5ef9103ebadf98dd9c2
         | 5 => 0x3eb3617495b23eb9d15a4a8d4a739135fdd8c18497af
         | 6 => 0xccb2320dfd6937d60b2e8920d0d62d16ec4febce7f
         | 7 => 0x1eab58500459374042834718d3bfff3c850a900fe
         | 8 => 0x3b7f5d19df3e5431ee4575b382543cad5686497
         | 9 => 0x639aea5f77950d5a50724963fa84f5e00a39b
         | 10 => 0x95ffa9bbd3c78f307bf357f3dd0dd6b33db
         | 11 => 0xd0dc7c5ac0c2b9b84d3bbac9b9768a0df
         | 12 => 0x112014f7c420ce6e04d7eb16adcbadb3
         | 13 => 0x15732d34a891638889467446944a90
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1144bb8d4e8c92dce156250ff46d4a5072cc42180c06b0d9b4a0
         | 1 => 0x3f5526962d2cda93c9ea9fa7c819c3bc13230d92ba2fdb2d4c7
         | 2 => 0x1db670290f65a3ea4f2f9abb1360c0cac2d4d2f66ed8c25198
         | 3 => 0x70dea18983ba99f15ec2af902107d981f5d706644f502714
         | 4 => 0x132ce54095bcdc882f22a54903902783ae1141b7697dda5
         | 5 => 0x29d7617c7a3e6999a66fbb704a253029688425fe54c5a
         | 6 => 0x4d6c633922925595e96fb91721ea0c38fca3f3ce0b9
         | 7 => 0x7e7b28f2724e88757d91d8b89dffa3c26be7f6254
         | 8 => 0xbc0257ba88d3fe5a43a0b3f760588f2fa57f8a8
         | 9 => 0x103fc54a49c0e6f2afd94e882b10a5d25888e9
         | 10 => 0x153e70821bfc3811057c474dd5650d303826
         | 11 => 0x1a92884b8702cf4a2b48233a5239869140
         | 12 => 0x2014e0be7534c1bbd5447fcc9b4c268e
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xcd3d5f6c10c475af5fc1efc149fa3d92d8dfe0cd7693972232a45
         | 1 => 0x409f6c46ffb86b7537a49162b6aac6cdc365ecd702862329a802
         | 2 => 0xcc31fdb614d8dbd33d8276dabd6f30ae45ae53a76d29beed25
         | 3 => 0x1e8bb44587349b5cf031d70e3797345619dc47e14400d823b
         | 4 => 0x3cfbd0ec4fe25f8dc63bfd1723bb55fa273c79054dd7763
         | 5 => 0x6aa0ed89da153ddfa683c3ba3b214a95e8928ecc79a0c
         | 6 => 0xa83fa2cd79d2f4301a7a5f4c1843bb19255eba0c3dd
         | 7 => 0xf4dfb26954229eb05d724e1125188c7a27242ee22
         | 8 => 0x14e4b7e8483c1cc0c8ad6e66bc60050dbd3a3ca3
         | 9 => 0x1b1a3c69e1237455db31bf02f613a0da1cfe9a
         | 10 => 0x21bd7a74a33b4358ed963cb68924088d94e8
         | 11 => 0x289f4e52d0f69cc559c98baf49936373c0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x51109fbcd3e661b9048bc4dcae92821bfb984424dfed660afa7a50
         | 1 => 0xfab37c6fc571a813386423ffeee1f5813afe120f3e0bac63e9eb
         | 2 => 0x24dacfe27c26f442f77d5d0c881041c6a0405a334685e376179
         | 3 => 0x48a9eca1da30b07c04114d78f392033d6935264a92770cc96
         | 4 => 0x7e4838975ec5b4865b574671621cab84528ffe1b2c7f320
         | 5 => 0xc72251bd56c106cec6e678d1405c9907084fd0549fb0a
         | 6 => 0x122a58beac9f153bbd9ecf5fdbdc19d7a3b74661708f
         | 7 => 0x18ea0b7636998c62139f9877d7be9df8e1a78effc9
         | 8 => 0x207e232f2d8af38670705670e46bccfba0e64d6c
         | 9 => 0x28acc05dc649267cfd6f0ecca12c3a6b10f7e7
         | 10 => 0x313c126f66969af85a17d9c45c69c2ce97d6
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1018cf6f3ec65d9858b60ab9e80bf73c837769ae0e7593b9e80600a
         | 1 => 0x2747387abbf7e8918cdc604a9cb346ccae96a65a9f14a69349923
         | 2 => 0x4f191e8b650fd8fe8b32e6a19aff66881a6ce43b51a3580e804
         | 3 => 0x8b9b102ce8f5d146762f4b3f38ffb305970f259f7e4a96047
         | 4 => 0xdf3dc5425ad3b2640d6cf2c236f65265c7dcc40fe4fe707
         | 5 => 0x14a326d0053bc86ebc6851abf7e0365de14e36208cad2c
         | 6 => 0x1ca90a21a4d05b3aa2cfb17d6cff6b31138d96ff6f28
         | 7 => 0x25cf182fc0e7d3f855b87f4e774090a9544c3ae8e0
         | 8 => 0x2fd220dfe2c732c79d3d2a5d168a771d4ace8380
         | 9 => 0x3a6b73355b932920a6e4282222ddfe4adbb40f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x268abb76057b49203cf79252b213c031bfc4a6c31d18177122b646c
         | 1 => 0x513d12b54f37895d7f83b15e312cb8d8e783cbe0926fda80fc668
         | 2 => 0x93c956c6feb742663173ccb0b79648909091ee72d502f8dc850
         | 3 => 0xf1da27f000f15d05d271b906953f710e70262bb844ad80370
         | 4 => 0x16ccff1b729a1c7c20b54fba41e3ecec1d141a25672c43a8
         | 5 => 0x2037119710024fc1dd941dce08dadcfce8aea41b45ddf7
         | 6 => 0x2b26119106d76fbde4a45b2616bed320c73d67354c46
         | 7 => 0x374e87bef08054844ff386ade8edea00c3d5248366
         | 8 => 0x445b6c8297dc0195f52ceadabb9d190ea56d8ec6
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x4f640066d552c9185a2a3b3696fcb5430f0e32b472a45cf7e7c3923
         | 1 => 0x96fd69809876c60a36de5e54ffb6459647df2fc75b7d861fcd67f
         | 2 => 0xff0216e54168f9daaeb7b284840dc192a391b3114ed4a8ce762
         | 3 => 0x18a51aa01c060b6b8788e0d9515c8fe41cb26c980b2af1d850
         | 4 => 0x238e28db2cd5868492be10c05e27a3dc69cdf9716b6e7e83
         | 5 => 0x307ce5b1555970fbe6e90bdc4f10f311ce64630e794447
         | 6 => 0x3f21028e353c7584ab53c5a22c699ed59be1124d2e50
         | 7 => 0x4f171d61fd20d56548dab73273c07ed8a0b9a06015
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x94f3e81e2513271c48c76dfdd625ea06e7f0d536d43a6d2d4839b51
         | 1 => 0x10617babaf1ce68535c101f8980ac05a2adace73e77934790a82a4
         | 2 => 0x1a1c60a120c12ee6c97ace95674e58b4911e83e1ea718662a57d
         | 3 => 0x2699c8176c3e4a11436f1a60de46c00a6047f34cad7e22b964
         | 4 => 0x35bbf0794d8483d970293336b61d7ccfc267f1d177a1c022
         | 5 => 0x47345519fa7a61c37fd04dee427e161fd28a4ad0ab9084
         | 6 => 0x5a93a831c3c5ae7852ae1a8970c3415ef4e9c40b887e
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x10628b91ffd551405ce12d8b381df56ec573ac598fb92acf9b3adfb4
         | 1 => 0x1b1b857bba03923a3c369f207ddb467c07edad7e158a8bdfc62320
         | 2 => 0x293b4002a145e4b7760669c16e8ab948b3ce42b963a7765d3b3e
         | 3 => 0x3abeb90c074dae1f721545fb6d4a7cf4deacbff9c8107ca09f
         | 4 => 0x4f633b754d54d27d36b46397370b7f992948cd6c83e972c1
         | 5 => 0x66b380ae4eb459b8786cd47a4c6ce37f00e7f9d08ed111
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x215798216e031071749c05a5c9050c728c630b4e615c98d4be
         | 3 => 0x3de574ad4c9eec1ac07dd159a4ee7ad6f7c09b853df61f8da
         | 4 => 0x2391501b82f35b46f92bbc88d92e878a27396c1d54875eec
         | 5 => 0xade4256422bec7a61680ff213d0d0867d2e9e96d6a07a8
         | 6 => 0x22bed9d4da1df67571d8aa27d619859da0323688de235
         | 7 => 0x51b07bad9d8a8de0b2c90fc387c0769b7856281c8af
         | 8 => 0x9bb6a4976b4f1adeff24809c2e9c6dafceb02c616
         | 9 => 0x1009621842f461492d0f136e5b545664d298d5c6
         | 10 => 0x17ce65f6908ebd1bf9a2a9c125355079beb8d6
         | 11 => 0x20b783216f39e2bbefaa2eba07f1f625d4f7
         | 12 => 0x2a6805c3d3533a65a800e8d4b088e7d525
         | 13 => 0x3485fbd287140dde4eb9e2693401579a
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x35e9a38d7dab33e6311140c892310a43ada378ec6d605739854adf
         | 1 => 0xbc497becf1d990df845a2e132d6e705d2d7eddd068f33fe0d85b3
         | 2 => 0x54ca59befad498fe5db6507d8a2ff82aed349b15ae00f3a215fd
         | 3 => 0x13a55312f4bb6a481d62b50b766b476556afcb6217199a1acf9
         | 4 => 0x346249d1c40758183116afe2a8464b583fa39f474a5c96b37
         | 5 => 0x705cdf57a393116ba2523b5def0353fe6432249effea13d
         | 6 => 0xcca20cc576d7fe62640bc3caf020f8cde900dc019ebae
         | 7 => 0x1495f2c2ff598e570b86e2774ca3b2e791d4af5fc0b0
         | 8 => 0x1e2e322de8002e6579e8ef8c34be71ab507d993111
         | 9 => 0x2933a2c839dd218dfa77b9084431492cb81bea32
         | 10 => 0x3539641910886712e470fb533b22bb5427a340
         | 11 => 0x41d462c25586c154531e5e22a4fcb5ae06e3
         | 12 => 0x4ea42ab6d271cc550629db9d8a02ec314a
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x25f7f2f2e3361613f43f431284b74730b4953aa18be0ca2743058c83
         | 1 => 0xb8755ccf43144451883b7e8debe4d45724549d96f6801c691d6bda
         | 2 => 0x239160d81b753ea738a3f98c74dc27560cede3805e1c2259c3b4c
         | 3 => 0x538218bd21e00c13460da83f35cfaec90cd4820308a1fcd143f
         | 4 => 0xa3f5fe6f5b7b18cbb9b2788c0f4c946e533ec6d869107bbb0
         | 5 => 0x11a5d82c61317c2ee4090c23f15892e92901641fecad3a5c
         | 6 => 0x1b74aa91d5e57b62150cbcc2643a9ca4d815fd174ac6ee
         | 7 => 0x276ef1ed3000f8880d63e61660205e7b53a681b2c724
         | 8 => 0x352a6a095bd3ae595f02a6f51c7d6cb69a4987336c
         | 9 => 0x4428aef150c7baa0fe39e7f37d1bd33973b1b434
         | 10 => 0x53ea238de19fd888a15b2e97f5a88ac9f247fb
         | 11 => 0x63f98ba0a747768ab3776921e783fc49d150
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xe9202e1e21c994840ab69932e44dad5ddf40e4eaad1635a1ec35b48b
         | 1 => 0x2be8464fb2d149497f85a0bb27555ad679843b5887726e045828668
         | 2 => 0x653f18768fd0675502ecedd88cccf0d8daa295d81bc5c0256793a
         | 3 => 0xc442e25fdabc8aceae031f6d09e7c18651d26e91b932f994e60
         | 4 => 0x14feefd8b9041bb513723aa90ff90220d782109e5a926f2e99
         | 5 => 0x20a59388003e969d4e66f8816c8ae9d8c8c185d405a8b359
         | 6 => 0x2f06d257a41b90d25af7b7af92fec3fa9144c9a4800dee
         | 7 => 0x3fb3b243ab46a9ee98a65511956f172537efc3535437
         | 8 => 0x521bcc0bf441b2bd925741b8f6bf329dacf60bc25d
         | 9 => 0x65a582335d191990360e71c511cdda4f086d486f
         | 10 => 0x79be7cfb2086beecaf43feb484b0da43c8ded2
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2d7a28ff4629847e338dc2faef2542c5ca2bf71cae268c81b4ecd3fc3
         | 1 => 0x6ca39553b3f1f7ae4229262deb56d52ae817553fe5780a836393848
         | 2 => 0xd6f47c5362e4fd0bf825963a9b629e08752b516aa1ff662f0085d
         | 3 => 0x17584cf7b62ab97154c5914d4cd2bf241b87932d82364f9e0eb8
         | 4 => 0x24cd90cff76d81466b7954dd4f3149d2c1acc1f430615f5efc
         | 5 => 0x35b7e2bf14a7e6cca3b4446b54e0497ef92f5fe60abac78b
         | 6 => 0x49acee87e4bb8e6296178480cc1c0ca8de10d66eaacde0
         | 7 => 0x600cd027fa5f2212e7ceb73b6f9b1fd9a66d4c0d4dc0
         | 8 => 0x7820841618aae8c5ebb695c7e27802b0ba5c186de4
         | 9 => 0x91313a3cf57892d22fb2b10a19b28ac565486916
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x6b75f532292ca0e9417d03c4a0941ffc7fd08730e6d92e65661454443
         | 1 => 0xde56f0669f024f2cd4dcfb087df279465adc3d1d3fd140dc633ea06
         | 2 => 0x18dfd86934c8da7604b97fed35f71b885e8f5755491bf92b0c7e20
         | 3 => 0x281dcd7a17a09db89a6371886c1097fd94760a704d14d938497f
         | 4 => 0x3bb35d808c65eeb34fcdbf0fb2f6c208e728cb3386134b6d87
         | 5 => 0x534a1d8930c6cf9e4372ef7a1517b486f1a4404ecbdb1156
         | 6 => 0x6e3ab880267185b095a1a30f0872574fd6982a6ed37cdd
         | 7 => 0x8bb0de4c39b08b68c4374a77dfb05086101ebefaf927
         | 8 => 0xaacb2e67b917236e770a52a0a3b87b8508bf7e6f22
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xdaf7c137a5d35423d3fbe08bbc5d5108282e4fada5e6a7abdfe661bfe
         | 1 => 0x1997ea076c2b4b7eb70acc98eba884e11422401ed68f68b33da554aa
         | 2 => 0x2a93e842dded4d367b1f227b26bc395e0a7d82e7bc0db9ea34a293
         | 3 => 0x40eebe20048b6910fc886d7a1d814bc0f71b654655a30545b801
         | 4 => 0x5c7a263dce5466e7f6078bce928c73f54f45b59ca3b4e2af02
         | 5 => 0x7c96c90715093c49b08f11b06771c0ebe131dab206548c1d
         | 6 => 0xa058fb60f3af3267af6c830a3be5c75e34aed0d66bbc1b
         | 7 => 0xc6b1b20d709d4134aa82f08fe620a37abbd040920691
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x196fbdc05500c2124cdd7de5d5baf07486d5465c952099bf6ec560e17f
         | 1 => 0x2c108a5812fdd7e7f9b98a06055a1b8d6a0d2cfb407a3ec9ca060187
         | 2 => 0x453eb1ebebf5d2cc93ddbec3ba0bceec924f4e83b68c3faef428f7
         | 3 => 0x6505ed7aca0c2020f9d794660f31684a9129706740161f37d501
         | 4 => 0x8ae55386ed83aed8424ea94211f9b69d67b1bcb5086e16e14a
         | 5 => 0xb5e80b8a4d4a94af88e12c4886e72c2551c2357144bb9271
         | 6 => 0xe4d3ee6155410178fe995f9fbf943615f71b291ea6a7b5
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2c6483be51ddd89d5d83cff81a9452d50c50d85f2bff0f78c9937b317b
         | 1 => 0x4860272ae6887aaf360e77603a8cd70abc8dce3648710a1d821eb043
         | 2 => 0x6c9a40375416104d34c115922d0fc6a5e9fbcba68385b774f00b68
         | 3 => 0x98c843631b7a3be5c7831dc9f17c86267c7e90cc9eee47317e9b
         | 4 => 0xcc03643d76f5bd2344eaf5c0f8671fd8e79109adf10de7f6ee
         | 5 => 0x104f1a7e0e16b8ef15bbe520af90d01240221f2d91ec1093c
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x7572e7a6def2433f7708973d08292dcfce0c50aaa959a874dc3f
        | 3 => 0xac7dd9565f98cce597c2b73102ed40d95d4f5c40f8290bb5917
        | 4 => 0x578f142b46c4a717511356089bf8faf5d542f6a37ce287e262
        | 5 => 0x182bd29f2ebda796c5f1036e5b2ad13fba0534508ea49a507
        | 6 => 0x470781bdb899ac452bd17325e510ba0f3c6904f79230dc8
        | 7 => 0x9c9022328119114b6848484d6dfffb371a1b23c4f1608
        | 8 => 0x11d430edaa6d14c535013f6c6ee914386c14fcab109e
        | 9 => 0x1c677bcf97e4ad34a24041fc05bc498b33f4b98b14
        | 10 => 0x28f65e80b00a7f21969c8aac458769a31df1a1d9
        | 11 => 0x36ba11114451906cea738d3e494e68287ff6fb
        | 12 => 0x44dbd196d85c236b95805b443f27b83de7b4
        | 13 => 0x529536cc3944baf312d215ed9669e2d567
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x11c6fd2f0e69f125c53c60dbaf5a232f9ac2925d5e33fd0325fe25f90
        | 1 => 0x22d9470b27a16196669fe35648354e2e300659a71b427526faa122b9
        | 2 => 0xd59deb7c451c56873bf4b7559b5f11422de871dc72f013b099dfa1
        | 3 => 0x2c7e1aaa0b27d6f004b59f3fa590989e7e2545e60b39021d076c4
        | 4 => 0x6db2a173334e15435cf9abbfb5b79b5155a0b70e5d4032fb139
        | 5 => 0xdd9d872e88c95123819063283eb8b142b45a70219af0852bf
        | 6 => 0x1813031ea2cfbdf4c81bc99e03bc02221c652e031253dc2d
        | 7 => 0x255e3abfe431585af1e9e34c6cc41617f32557d29ed5c8
        | 8 => 0x352d18d615647edb7523150474cecacb9cdc60c2f059
        | 9 => 0x46aaeb241bc2c643769630a442f5710e22566da99b
        | 10 => 0x58e418ca919d219a8cb738ad4e85493dc721fb90
        | 11 => 0x6ae9e1a49cbd9adc8d5efa58f645a5fdb1685f
        | 12 => 0x7bebb8104203d41f1daa70b00cd05b4cefd9
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x6dfa00558ef23bc376f0ab7a6b13a14f972efc09fbeb876d8211b4fd3e
        | 1 => 0x1d04617650cf3abf39ec4de0e21544c0a666ed258f5638c819ae48f7c
        | 2 => 0x50cd448b9a52145d7072b214ed6f6ed384320faa4ced70ad8d9935e
        | 3 => 0xaf61789b4793cbd86e8e553f461fea1c035c1115f1a5705a5c85d
        | 4 => 0x144c8a3d371200857f92f542472298426937dcb2a2836290601e
        | 5 => 0x216dd8318b8db4b242d481fe41b995e4c2bddd6e5bc903312f
        | 6 => 0x3230c5224217046eb696e57717f79f1e225d12b9b9bd3a66
        | 7 => 0x45fb3b3187a50b70e91800bede6da1e79751a3b7c0731c
        | 8 => 0x5be117fc39ff5d5c22ddf57a6c27945a114f5cbe8a71
        | 9 => 0x72caba3817056725edfb2c0ee128ff644daee1b28d
        | 10 => 0x899c25413214d224c506c0ec5c3c7756a69a1618
        | 11 => 0x9f544dceed4b2b3dace46fbc5c372cca1212a9
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x25b7ac869a1a84e99a064d2c360f606d5db2b5591850ffde020c236bbef
        | 1 => 0x661fa92e141be04a31a4dbe376c7a9565ce9e022533914b6d9d8e19ad
        | 2 => 0xd8ea0c8f3208558d6eca9eba1e66539ea058fcfa8aac96fe0137c1e
        | 3 => 0x18b0097ede828dbc331f6a885f6911f4bb986fd4c7e84f8b49d77f
        | 4 => 0x284de3c3a72d56139fdee79830cc13855778163097c42e23b118
        | 5 => 0x3c62ae7815043f9afed406a01b7b7bcda1b823963797620c15
        | 6 => 0x545badaeacbd61bb9034bfa90446850102a3f27fc11e752a
        | 7 => 0x6f3be2f8bcf805b884c86025ebc3ea8d61a0c8f2ca9ff4
        | 8 => 0x8bc47e1449e850fd1e0232ac636720c89915b04720b0
        | 9 => 0xa8a051fe2318565ecb905a40d07e94883964818981
        | 10 => 0xc48b135305cf33decec13702d8b50c67f7e8630f
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6d74b26d3aea592b9504f82f9ae4a125954f4e5eb0ca2ecb60755276e0f
        | 1 => 0xef818ebc049d345ce2cf34d7c4d9aed79ad762786a7a2cbb17264983f
        | 2 => 0x1ba989da7df5e25662a18ed22eeb45e1a95437734ed026befb589a56
        | 3 => 0x2d9ec5b1b6914ee0d717612a998c66146e27795ce07160ca441a0d
        | 4 => 0x4513f105c623a07e02bb998db93707008acd67d44f5b18b4880a
        | 5 => 0x61990d084a57b2a5e5caaeb526942c57e3684b9c444cdcfcad
        | 6 => 0x822c139449ee4e85ee39e288238aeb2cd36db3b8ee626d49
        | 7 => 0xa56843102a3460db2d94c941c05add4960ac9fa9f7f835
        | 8 => 0xc9b7ae81c28b0207366600d4561e69544340985acba0
        | 9 => 0xed8351909cae9ea48a678f74ad988383ec52a0709b
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf51004a467c529a9b1677eae5f1a781518b4787aee932bc68d50aa2d1b6
        | 1 => 0x1d6c8b59dccc139e68509775003f9a8f4b22caf0314021f9dd0d1e0a00
        | 2 => 0x31b10d969a87926a6a341c6fb8d6e37d56328dfec00db3001e1e27fe
        | 3 => 0x4c9dd3ad57819a803ab72a2920082e70c2ae60ccefd00436e16bbf
        | 4 => 0x6e0bfa4f21b168b99b93bd51dd4b996c9ae09837c563c8f76bce
        | 5 => 0x950f75932a240af93eba9bf57d68f1ffcc80890697bf059b8c
        | 6 => 0xc0279bcae0f0cc7c09a62c33c56f55c2d28af75bd494aa11
        | 7 => 0xed7b6f36a4aff140e0097896fb4da60d139884e841f236
        | 8 => 0x11b14620f4566bdb76a21aa21e633ef89f5468612fec5
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1de84d3fa3672c7cdaeed8317b879d34cb9b211f3a66a8f7b52f2efec85c
        | 1 => 0x3477cab90a67186cad5bae9c06dbe4156ba9318d5e270d55f6b29893b7
        | 2 => 0x52fed4ba48abd3c53d8ee0b0ea27ee73ab2f4d0a9899bca415a271d5
        | 3 => 0x79ab45c8f9fd5e148edbed0c9046a496d7e78ee0d3a5b2addc2cc7
        | 4 => 0xa7d528d09877e74bcffaa614b70f701a5a541b17c34db064a9bc
        | 5 => 0xdbfad052deba6118f6ccff1adc427627c81fc26e54d61b699e
        | 6 => 0x114071e5c0d885d0257cd7d7537154155e83fabc78ebeb811
        | 7 => 0x14d9bda761dde7bad69e0f1ad520ba3273fe052f2760f6f
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x35abf691cdecd51713a2ab7da5849e3181236c6a22eaeaed454535d2e9d1
        | 1 => 0x57f045c98d611282fe435c0319d62b16c7f2670f66c744a189888ff920
        | 2 => 0x8434e3f444a5c297e36d6e641bb65938fd235932a5ae6562d1433871
        | 3 => 0xba309457da419807c5dd0fc7aa3288d4de7f1ed10a496bad5236e7
        | 4 => 0xf89485bdc796db536d876ae66c486cb588e25f5ab2521aa2977e
        | 5 => 0x13d2873fe08fbfa952e6df4aafd72388cb34435e932a96ebd10
        | 6 => 0x185279aad7052217cd4397842b0bcc33cae2336cc8474f5e5
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5af0004477b93d11c92a26813f6420b297e3d01b9f56972fd3742f42e6b6
        | 1 => 0x8d29b7082f28840b56d3e550b1788182c788d5098558f8294afcb09dac
        | 2 => 0xcba5739a323abe3cac50463439ca779fffee4329cf6ed82472e50d75
        | 3 => 0x11572e36436db2fbf4039b475565810fd722c89adc30be69ea1ae61
        | 4 => 0x1686dad955c5941e2cfcb7e9b5fb099b5d125e238db4292b3620b
        | 5 => 0x1c17eb20a630131ba22366346d7fe24fe619fbe35aa509f11b4
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf13_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad13_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf13_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf13_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf13_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf13_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf13_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf13_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf13_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf13_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf13_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf13_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf13_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf13_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf13_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf13_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf13_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf13_32 8 15 16
def radBank13_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad13_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank13_32.get ((j * 9 + k) * 32 + m) else 0
def quota13_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,4283125,75792057666), (1,25505769487825,379920321060436), (2,189769366048879,253936380397908), (3,6429,34658)]
 | 1 => [(0,4283125,75792057666), (1,25505769487825,379920321060436), (2,189769366048879,253936380397908), (3,6429,34658)]
 | 2 => [(0,4283125,75792057666), (1,25505769487825,379920321060436), (2,189769366048879,253936380397908), (3,6429,34658)]
 | 3 => [(0,4283125,75792057666), (1,25505769487825,379920321060436), (2,189769366048879,253936380397908), (3,6429,34658)]
 | 4 => [(0,242422125,129235175251), (1,1206292350320027,1943438565424538), (2,921785499,2442306542)]
 | 5 => [(0,242422125,129235175251), (1,1206292350320027,1943438565424538), (2,921785499,2442306542)]
 | 6 => [(0,3212082148825,63196000697739), (1,4081556608984277,4339458714578078), (2,2143,249054)]
 | 7 => [(0,3212082148825,63196000697739), (1,4081556608984277,4339458714578078), (2,2143,249054)]
 | 8 => [(0,24550030646,52271299171), (1,27721268525,52271299171)]
 | 9 => [(0,24550030646,52271299171), (1,27721268525,52271299171)]
 | 10 => [(0,727994,975229), (1,247235,975229)]
 | 11 => [(0,727994,975229), (1,247235,975229)]
 | 12 => [(0,178,193), (1,15,193)]
 | 13 => [(0,178,193), (1,15,193)]
 | _ => [(0, 1, 1)]
def scalar0_13_32 : ℕ → ℕ
 | 9 => 0xd2e0893c497416f31b63354b27ea848d5482
 | 10 => 0x1580d62e247bf6f8858767db209115708b4c8
 | 11 => 0x221284fac8281d57e770206067820c8e9f20d
 | 12 => 0x34b96430712e2393e6312a9ac1a885f41fa8e
 | 13 => 0x5000b46029afe662b72be006bea59863655e1
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_13_32 : PairBank := eval%
 buildGuardBank 13 9 stateBankCell gBankQ13 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_13_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_13_32 : PairBank := eval%
 buildStepBankFast 13 32 9 15 rad13_32 quota13_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_13_32
def bankAt13_32 : ℕ → PairBank
 | 0 => bank0_13_32 | 1 => bank1_13_32 | 2 => bank2_13_32 | 3 => bank3_13_32
 | 4 => bank4_13_32 | 5 => bank5_13_32 | 6 => bank6_13_32 | 7 => bank7_13_32
 | 8 => bank8_13_32 | 9 => bank9_13_32 | 10 => bank10_13_32 | _ => bank11_13_32
noncomputable section
def V13_32 : ChainDetailed.Page := pageOf 13 9 bankAt13_32
def Oe13_32 : ExactOffers := exactOffersOf 13 32 rad13_32 quota13_32 sharedEBank
def O13_32 : Offers := offersOf 13 32 rad13_32 quota13_32 sharedEBank
def G13_32 : Mix.State → ℕ → ℚ := guardOf 13 gBankQ13
end
end Uniform2754.ChainDetailed.Product.Cell13_32

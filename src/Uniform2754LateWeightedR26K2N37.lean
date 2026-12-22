import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,37,26⟩
def factors := Factors.ofNum 5188 9459 5841

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨452,65538,0xd5c3b4da7d0aff3000000000000000000000000000000000000d7259e5e2c92f04000000000000000000000000000000000000d7531b1a8fd51b000d906cf50283323700d3fee634d5b09cf00d95ec7c9489836a00d55516c7238861c00d9d384ec8571e9700d5c436905a4122500db3663a1142020e00d7274135c230c4600db92f54b54bd22d00d75f3b1bbbeeab200dba22adbd8d505e00d10b021088883e5000000000000000000000000000000000000d9026fd4d68b98e000000000000000000000000000000000000d94fcef79d72503000000000000000000000000000000000000d983225612d43b800d74b127ee3125b400d72478fd1e6bd8600d7b9dacc664b1a100d7866cd355e755700d9265234510526c00d902bab7a17df6300d986431b2de434600d951b296badc05500d9f72a366c2477000d991226a6d57dfc00d9e63a06776902900d303dc2a36242fd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,65538,0xd966da4dc579fa300d928bd7ce9c2f6f00d9850cef2ed1cad00d93ef1e5c9ab5ea00d99427c16dd1d5100d94145311ae175300d9829937ab51d5f00d91c64f6d7818e200d92121943188d2600d7194c17b6c2c1500d351305033a8e9f00cf1660c793d90ad⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69644,0xd7876d8c727562600d78d1cb7161d8d100d790d86d4d038a000d5bd051d2aa6f9c00d5e53c30359129100d5fc262e665190500cf555398d56287000d1eb89b86fdc02200d34cd8b6a35c57f00dd433d48bee6a6400d91a1c1f0af8a5b00dd273e8e94ac5df00d7faacdf945363300dbf1d751ebadc1700d793638c076778800db6ee7bfe54f1f900d7055843d7a0b0100d988b90d603072000d38223835b8f4f400d31d297db7c2e0600c94193e2d4122e700d7882ade9a07ab700d78dda093dafd6200d79195bf7495d3000d5be1c14d74f7d400d5e65327e239aca00d5fd3d2612fa13d00cf59fd4f2acd6b300d1edde939a9174300d34e032438b711000dba0640aac0ebf000d91a944abd1ad3d00db7d94981cd6de700d7fb8b0feede2c000db42c04f047776a00d79420de2ef9c1900d9de0224d84e66400d705e3bfadf4f1d00d900c9d0e32f07300d3834df0f0ea08300d15b6049cefd87e00c94886c6545c3e6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,77371,0xd56362ffb577d4b00d568ff2fcab9ed40000000000000000000d35c7c377d5aa6600d37bbcb9f64427c0000000000000000000cbe802bf69a2d6500cf2b0f63b05b68900db8b09faf8f9d8e00d74c0b9fef6be9d00db42d09287b156900d709363676ff0dd00d9deb1ded67c04e00d56cddd6416a0bb00d931d1af45d430a00d3904e367fa745900d713533aacd5f5d00cfbba328ccdae3900cdb9d675537e39c00c5700402ff0a2f30000000000000000000d564c92772ab66700d56a6787eb4960e0000000000000000000d35e1a8f92c701f00d37d6640c2955fa0000000000000000000cbeef423180d09500cf2d27a85d0666c00db004724857f7ae00d74d3747fe4402500d9a49d7560f6e4400d70a2d8d95c3cce00d938e673ca50c6200d56e47ac2be000e00d791d7db0cc022d00d391fed5df684a900d56b6f1ac26e88700cfbdf3af1aa58e200cd22ab12b562f5500c550ac96f7e2f1c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨568,82793,0xd310bba9c2bbcd6000000000000000000000000000000000000cfe94103c9436da000000000000000000000000000000000000c98b1f47c636f2500d96e9678a685d6e00d52c59f75f7e59f00d916db765e5f71700d3bcb1c93a89ca200d77b5db6974a26500d314a59a19622b400d5b45cfe34015b000d108b5bea13d3ce00d35046d1a0f4c4100cba45457a26029300c9fbba47bbb5fca00c14b44725c5bf70000000000000000000000000000000000000d3124de2eb79e04000000000000000000000000000000000000cfec2167553daf0000000000000000000000000000000000000c98b6045948e8d300d7dde2e7e340b1d00d52dfd7544288c700d76d49f30c87bc600d3bf2b622973e9300d5f2c88b910b53100d3163b14d3c5e3c00d5209e3b0421c4e00d10a347e29bbdf300d1bff4daa1be41f00cba530504fc874f00c9541909b097e6c00c13728f4b20ba05⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨641,87012,0xd574efbbb37f49300d1cd69d79ea8d8700d50e232115be3c300d141d360299b0b400d357a9e103a95f500cf6ec3ec47c9fc200d168f03ae9d252300cd2fce98493c0ae00cdd92b1cfb1761f00c732ee135725e3a00c546f6325e02c4900bbd8679c32aadc7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨526,90913,0xcb8eb968c57f36e00cb9bb3dfd1338a900cba439f96a8e59c00c7d8cb87da8b98500c9175b938db200f00c92fd5faa471dd648bf9a382a57eb3a000c30e0316541fd4c00c36d063faadc11900d38641ce0a4da1400cf341b2e76a3b9400d30b70c262d040000cd9677884f9b3b800d13bf578dbbe99900cbaa089fd85b4b500cf29c95e416c4f900c93f5e69dc330b200cb4077eb2dda7e700c3a72c39d868c3300c19de2c8c86b29a00b92bbae1235f7c200cb9228b1b35907700cb9f2328bf0d5b300cba7a94258682a400c7deec1d13b5ae000c91a6bde2a470bc00c932e6454106e8448bfb97a4c93878b600c3133478a46be8e00c37237a1fb2825b00d36eed39ed1acaa00cf3644c9603e71300d1fa2d49b33702900cd99668c7e7f36f00d12cb177abdd26900cbad77e8c6351be00cf1eb0f189b15b000c9426eb478c816100cb3de8b5c2e00ed00c3ac5d9c28b4d7500c194aff5065310a00b9368e0b2f1c32b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨581,93986,0xc7bed2dbbf5eacd00c7ccfec818b453a0000000000000000000c50ea2090c0156300c53e3e23dbeb80b0000000000000000000bd36c667730abe000bf5858d66b1c4e300cfd7c1e7a8a8dfc00cb6f65361fe9ecd00cf38908814ef04f00c9d3c0171c0b02900cd64609291fd5cd00c7d6de1a9d7252900cb4a51e0c09408a00c55e0754155112500c784361c310e91b00bff6726a2945c9d00bdf83f3fdf4899900b56643b524ca5d50000000000000000000c7c6cdcfbc8cf1700c7d50e116f71ff50000000000000000000c51550e4248820c00c5452bdf78f0ce90000000000000000000bd52a523dd8546600bf65980970fa40e00cfbc99d2afd463200cb74d759f7621da00cf288bef6162fdd00c9dafefcad5d6e900cd53d02a40d11b100c7defb3e52e76b700cb3ddd4144af5e600c5651cf5f82f92d00c77c02ed343445400c102561b7ee30f800bded4dbe2de906300b5755db1af9fca5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨634,95477,0xc3fb971556dab56000000000000000000000000000000000000c14f38961de1157000000000000000000000000000000000000b9f3b18e44da83900cd0c91903d76e6900c79f9141ee3802300cb5ede89c6f2b9f00c704f743f3ea6dc00c98bb3e1db691a800c504213363a3e9200c76edd3ed84ab1900c17f2b9fc013adc00c3b9d646dc95aa300bbec565bb117ef800bb1c65f29a0494800b1642e15ab181ba000000000000000000000000000000000000c50a4a97dc159dc000000000000000000000000000000000000c16520b5436c293000000000000000000000000000000000000bb271610c115feb00cfbc63fbc333f5c00c7b0c60d53d454100cf224904e4c498b00c7103a7f90f5ed700cd4760967fd278900c510b46256c69bc00cb2f84b31a59ebb00c19597ecd05f78c00c76d8bb3284722b00bd0db6ae068a20100bdd69550648904300b1a7708d3eb14be⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1471,96115,0xcbee440050ffabe00c3ee365347b848e00cb40a5a70e82cea00c33578c0263bc4e00c96633086c63b8200c133c671997328b00c745b5a2c70e79700bdb9925c7edbf0a00c372b506f16562000b7ed9416a117cd700b9cfbdbd06b772c00adaca431ef48967⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨855,114502,0xbf1adff2664a03800bf25f09d9a17b8600bf2d35080d452e400bb11cf0b6f2651f00bb43e5299290adf00bb606f07b79190748b1e5e5ad44a834b00b5179986805058c00b5785cb827290f700c927f9f81a20fc800c369fc0f499f3d300c7422db655bf6df00c1792d09e7ba62200c52a8c404bb330d00bf32288531c356e00c1bf20780466fc600bb728b126457a7d00bd977f94a60b22a00b5b394e56dd203400b3fde6461cb72d900ab0e25f10a61943⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,112148,0xbb29cfc78fa853e00bb3493063c73c430000000000000000000b735fd2eef6d0f100b76d5a0d850b4300000000000000000000af4771a1048447a00b15ac9f9b14ad7700c524b52b582165700bf61f72571191d800c3453f98101903400bd791d153a06fbf00c135ee6a8ee5eda00bb3c17980c9d84000bde6b53060bc21300b792518f5a022db00b9f1bdb6db8978c00b1fcabbd9c3d37400b113ed5dafbb92b00a722e84e61f0257⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨327,110646,0xb749af10c4e6026000000000000000000000000000000000000b37ba355bdb599e000000000000000000000000000000000000abeec7563da25a400c12d141033c473a00bb6b9cc65d2b34900bf53a8c3d81b94600b98a2a1da6b30e300bd4aa58729397a200b752a6b743dc5a000bb0a82c9fe29f3300b3b327e332ab48300b719040b54a5ebc00ade4cd7a214888a00ad2c4f16b7b1f7c00a313cd2e95bf710⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨355,109958,0xbd420a06cdab48700b782ed749d620aa00bb6d4a90032932100b5a5a6befecf66300b964902615e99b600b369e3517905d1600b71babcb604def100afb92fb53e5e63500b3196555a87f16f00a974c67ef69583400a922b46c82a2593009dc2c5914c84f87⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,110688,0xaf5b87505a678c100af6855987ffd9ed00af70bead6c939b400ab501e8707337b800ab8e81783ac7b9c00abb20d7e9f76c1348a1e8766231ded6600a542c28f368dc5200a5b627bec5ad16f00b95d635325d3add00b39f15284405f2100b78845362506d7c00b1be58e193e8f4300b57714b1b0c84d800af76798ebf20cfc00b31e4809a58fed400abc89c0b4ddca9500adfffdfffff483500a5fcc7325ecf1ef00a5104576647bd94009b2234bc31ee241⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,111586,0xab728d3f2a88c0e00ab7f793cb27dc130000000000000000000a778ddd55496e2900a7bd6e0b1a988e800000000000000000009f6f1f871b1427800a194351ccbcc9ce00b5744581ed6bf1000afb56131aa21fcb00b39f2d9ee2c27e200add3a7341a506f600b18c834d754762a00ab887dd9f25c81f00af34ec7f9b2c75600a7eb395bdc5b52700ab33126f81453a700a3299fcb8c5fbf000a146a7b5ce4feef00975420f8eec58bd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨300,111719,0xa79a103f782ebb4000000000000000000000000000000000000a3cb794f245f9c70000000000000000000000000000000000009d1e5136166b5e700b18d941cf5aba7b00abcfc6087e871d500afbbbb85d0e746900a9f11a21e4967b100adaa74ab0e6927e00a7a508d9fcfffcb00ab5144ff371b2b000a507ef84e57514900a759daebd46b05e009f1cef5721e378f009d70fdfc9dee1e1009346b6a127ac5d5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111801,0xadae41b9d62b87300a7f224fa68a040700abdfaac07421ac500a70aa1996c7379800a9cb742748e3a5100a3c09f58fb14ecc00a765a375f2a2df600a10ab994c06c1d300a35a2cb4fa2be570099b4eb23a5e80d8009957a8c88c501fe008df1b386b09745b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112546,0x9fb24a16c045190009fc17ccc89e06e6009fcba143680684f009ba4c9bb0397fae009bed8b575e5ab73009d0b566458566a8009340489c68b2da700959be06e269583b00970d0007e9debb300a9ce3b4483bd11100a50ad87ca6d5e8800a7fe3f287d9b0e000a31a003ab2e0cb900a5dfed609f3b131009fd258b92a90f0200a3680cfd432cff4009d1843036bac9ba009f3e0f25a809976009734ff2bffb371c009537b9ad2229a9e008b5e1ea094d129c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112973,0x9bcfc86f105dbbb009bdf61450cca253000000000000000000097dbf521606cf17009916d047ee53e1500000000000000000008fda22f4d6558d6009308e230549289b00a5e2ea6dffb3f6800a11655e2eb1a02e00a50a0efd6c8e243009f260b1df016c9800a1f71028d34a5d2009bea1d3ad1a4415009f8470b5b09843b009931a3fa757de0a009b819e1a264b28100937777827711a110091894d4fc8ddd8c0087ab77ad0e46bc3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112470,0x97f6f2174cd8ce000000000000000000000000000000000000095194fd480aa1ce0000000000000000000000000000000000008d3150b98deead400a1f2e39951aceb7009d1fa4b177ee82900a114426e64073db009b31f8ef25bf103009f07e23ae3c41960099020ad58173958009b9f2e2badcb7c4009542804ab9645f60097a851290dcbf77008f5835422166c99008d21c9b2e1cc293007dc04fdc3cd78ed⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112131,0x9dfefef54cefd03009926a5879174cab009d1b68aa4ce6ede009739bcf28d2249c009b0df046810588600950627629dd9bd90097a0442d40ba43800913173ed43c9cdc009385b218ced09ed00896f86b995823a600835e2552d0da25b00758fd27c056c04b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113106,0x8fc144798f34e74008fd98256ccb7325008fe73c1e9878bfc008b6a665132127a5008bd278bc7a35fec008d02daa63b1586f007fcd5953520d31600851691b34e2d86d00857d05544961bae009b02e1125b4c69a0095296eb74a78b0800991b1ea1b4e6aaa009336c01ab3567a9009704e3d530ccc26008ff096569665fee009376e8e71139061008d1309daffe14cf008f1eb5ef1a3c9300085b996ef6ab967300798f1d613cb873e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114768,0x8ba7e3cf25652a8008bbcd12bfc1ceae000000000000000000087543cd93fe255b0087b86e27a29653a00000000000000000007b5b81f0340d23200811f4075beca77c0095f64fd1fb205d000911ec0f69b61dab00950e5fa905600fc008f2668137c28c930091e93dab37a3978008bcab1215511847008f5dd3a4a3ace5c0087f62fcb6c6c41d008b258b0677641e20081c7806b78bc8410000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115828,0x87962943626b5350000000000000000000000000000000000008367aa380aa6213000000000000000000000000000000000000776656c580bf2f60091d8e05e51837cc008d0ce0d1d3d609a008ff89c8c070437a008b119d8b2b3413d008dc4f87bf1dae6e0087a603d9a940006008b43e9ba0ce3da40083c237197be6d7800871a04891f85044007d5767264f8770f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116578,0x8db554a8c37d8460087eff045d5b32f8008bcf183d05c7e400085f419fbac6cd5c00899a2312e5d270f0083793b5068dc93a00871c182cf78ee81007f676d82b66231c0081c17026e2ecc190073ac62d03621b800000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 947474330251375341944427350812291976648660114699263504518477911

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

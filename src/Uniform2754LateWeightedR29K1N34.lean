import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,29⟩
def factors := Factors.ofNum 5280 9807 5956

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53401118816ba6000000000000000000000000000000000000d73401118816ba6000000000000000000000000000000000000d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨516,65538,0xd755e51fdf10e4500d72e45d4e4e1d0b00d7c84cd02f321b100d79381bbd3311cb00d92feecdae7e38c00d90b625cb3baf0900d992f40624bd55b00d95ced620269d9a00db03a177f2df9a400d99e1e37bd3222900d9f4174a6542ee200d1e8e0751ca8848⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨372,65538,0xd9488945aa59ac000d94ae6d1ba5b7fc00d94c74867898f0c00d90e33ab8e924b100d91a8976118c56200d92190ba3b872a800d316761b554cdd900d5776c0fea5e99700d5f79d83938190900dd503f6bd534bf800d934dcdc5ee095800dd6bb700034ba1a00d94bb2cd5b0103700dd7882e012e8bbd00d94d837acfa377400dd65a6991cdf14d00d926067a31ea66e00dd08aa695d7f7bb00d7230908a707d6200d5f5be54ec6dfe300cd4216c2e6f2c5100d949a1662e063dc00d94bfef23e0811800d94d8ca6fc4582900d90f41a6289a4e700d91b9770ab9459800d9229eb4d58f2dd00d31cde46c9950c100d57aa025a482b0c00d5fad1994da5a7e00dbbc8b2627e0f4400d935cb8348b353300dbe192b68bc97a800d94cbb7c9b9352d00dbf3669b935973700d94e9b9b535009000dbdbc549ef8db7400d9271474cbf26a300db6000271e5403e00d724a3138419e1c00d53bb8d17d8b3d500cd49589ea0d4423⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨323,69720,0xd79b14e159e3fb800d79f54d95e9da570000000000000000000d5e8f5817e7747f00d7036cc203fec850000000000000000000cfb694ff35fb3d800d1e4243a11c1d0300dd4fceda5ffdf7700d925307e9d40f4000dd327e7e0824fcf00d9070fae845c4a700dd0225346d0bdd800d7a23f2548144e700db7bb42efcf4e3300d70d2277bb5f95c00d990220573f68bb00d35dc64fc4eb56000d1b0bded399efb600c945ab4a4da92b00000000000000000000d79de9e044ba3cd00d7a22d1575d10da0000000000000000000d5ec808fb310e7b00d7053d1b97fddc80000000000000000000cfb9da19f41bed400d1e6c3610f9480400dbc087aca1b30e000d92711bad823d1900db9abc28949975000d908cbb3cc2fe8a00db5b13e7fd3839f00d7a51996484b76a00db007e6a7b6d7f600d70ef9af5ab7d0000d90f1f8e1793b7000d35f632f36bd28800d11de39cf4ca61c00c9311b784e154e0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨306,77679,0xd56eb615a9e4a58000000000000000000000000000000000000d3709b58264f4cd000000000000000000000000000000000000cd7098dfdc8228100db9a17ddbb9e23a00d7587568083910000db4d5b923bd80c700d71156d9095900000d9e93f9b7d0fa6200d572cb2ccc67bfa00d931c1545b7926600d387c636ce83b6500d703c5da5e5d2e100cf62614bd9a0c2100cddc80ebdc48f4000c534f4bf0835aa3000000000000000000000000000000000000d571ec021961e6b000000000000000000000000000000000000d373206d03fde5f000000000000000000000000000000000000cd6c746fcfcda2400db13e866271014d00d75bb3747f8da0600d9c28f30adc397200d713de0c64dedbf00d94be1bfa3f215b00d5760773f7d5aad00d7a14da529073b200d38a6a2347ce2cf00d5648ef3e16ea7e00cf6105077d2a19e00cd40d7f6df386d900c522d3f23d426fd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨478,83690,0xd7f422e7a91447b00d530c792392ac8a00d77977a3738001000d3bbe1a9858503800d5f86fb153c7c6b00d30b793bb36ea7b00d518a50501fc90800cfdcc9b4b05bdb000d18dea8c9fee1d700cb197c46d0b6c5a00c93467f9bb4054e00bfc97cb751452fd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨532,88574,0xcf3460888afdc9000cf3dd787fa76bc800cf440ee30636ab700cb8583c509a8cb000cbc8ef7ce0bb36000cbef59d6f7ff33842c35820a4ae6416d00c5e0e3d9a40555200c74794b1a871a6a00d7150654660b18d00d1ba10f99617f4b00d5866091177e7ff00d12c81fedb66d3200d3dd8bae20d022400cf484b11171641200d1d6571f7bb08d800cd03dd2ef3727b200cf1083f810208d400c77ce89f47f5c5600c5677d1bbb4d38200bd0539aa4393c3200cf36fdcb9d5786400cf4074cb0cd079c00cf46ac26189068a00cb8a7157edcd9dd00cbcddd0fc4e008d00cbf44769dc2406642c3753b6e3b6916200c5ea5d2d20ec46400c74c515b66e51f300d70aa8f9c35883f00d1bd1fb768d7fbe00d57a19304a043f200d12ea6fcc97e79300d3d10336adda08500cf4ae854296ffe500d1cee9c09266d1e00cd0653f86584e4900cf13362af3f385a00c781a54906693e000c563ebaf488a1b900bd1103add0e1973⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨603,92203,0xcb6747dc1417f1200cb7205caee75c460000000000000000000c7cae1ec2adf6c500c90b8adb3946e1d0000000000000000000bfff9008638dd8700c32b809e9fbdde600d36305bee60142e00cf16af63285945400d1e049ca7be134c00cd6afc0df44810b00d11942cb23fecdf00cb797fe1ea0e92f00cf0dcc7ecce675600c924f499b90b20500cb4d8d92f3442c600c3bb244b0a6605600c1a243c86c9374d00b92a79d144164810000000000000000000cb6da800d431beb00cb787569b34339f0000000000000000000c7d61f0c399c32700c9115bfd4c24a700000000000000000000c11a6e00985114100c337947cf0d296800d356b6309c42c3300cf1ac6e0649aa2400d1d29c85012c05a00cd709237f96db5200d1128d856727f0600cb7ffa0bfac889c00cf099c67c9b682b00c92ae5d2e4744be00cb4d485a7fc01ab00c3c81cc268c377100c1a1285d2f9c44900b937d421eae3b38⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨641,94065,0xc7a3277672db247000000000000000000000000000000000000c51e75c13aeacf5000000000000000000000000000000000000bd9793d142caa6a00cfa5f36dbdb67df00cb487e3a120f60900cf1819059c70ed700c9a3f0a9185d46d00cd427405df52e7100c7ad14ec34cb93500cb3253ea8d52f9a00c5457cb148b0a8300c77b09093a0a6cf00bfa585d58282fb000bdd2811e98e6d7900b51e225ec685c52000000000000000000000000000000000000c7af003558f70b3000000000000000000000000000000000000c5290809dda20ff000000000000000000000000000000000000bdc391a7563411f00cf97e5f85af5f1c00cb503e5f936691e00cf107c6a85fe95500c9ae69c5596ad9300cd3b087754d164900c7b90d87d2f6eea00cb2d82c2d75617c00c5507c77baf07c100c779a29a57f6ca800bfbc9fb1b1adb0700bdd2ee55e51244900b53469d5942ec1b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨857,95069,0xcf9ae298040327900c78a6615929de7300cf0da00dce1ff7500c5f32a0d19b76d900cd31527d2b88cd900c3f62365237cf4600cb195ab63de2e5c00c16946bcdc6a5e700c741999169146a200bb6e804bb51aca800bd788a27d3b387400b10ee906033e519⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1208,96082,0xbff19db95fb426600c101b1413d3bc8200c1078702cebb30a00bd1b50024c429ff00bd4e66355cd4d6600bd6b81fcf30ee2042b526338271f46c800b74a5eaf4f9727100b7bbd2a8f17a52d00c91db76db52512500c3b8f9d0e68ef4600c77221d3c0974cb00c31200e056b750300c59a349816f2c0000c10b80b26f5859100c36ca368ba68abb00bd7dfa9ec78561300bf80e07781ae3d200b900a0e83f5ace000b714ad0707e99ff00ad819ee5b5b77db00bff19db95fb426600c101b1413d3bc8200c1078702cebb30a00bd1b50024c429ff00bd4e66355cd4d6600bd6b81fcf30ee2042b526338271f46c800b74a5eaf4f9727100b7bbd2a8f17a52d00c91db76db52512500c3b8f9d0e68ef4600c77221d3c0974cb00c31200e056b750300c59a349816f2c0000c10b80b26f5859100c36ca368ba68abb00bd7dfa9ec78561300bf80e07781ae3d200b900a0e83f5ace000b714ad0707e99ff00ad819ee5b5b77db⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨512,96904,0xbd0eb431e41463500bd17d8ca0b656a60000000000000000000b9442406082b9b800b97ceec54da632c0000000000000000000b18fd73c4cd4c3e00b39f065c7f0251300c53599ef3aa5d9500bfdc15ef01c5cf700c38e0f3e2e33e7300bf25c7d9d5aadba00c1b7daa71f3289800bd1e3982b524fa700bf8e571cf2b543a00b9a2d7d5f4843e800bbd202b89f3a25500b52ea78b21fdc6900b337abb5ed880bf00a9ae619f1e1f5470000000000000000000bd0eb431e41463500bd17d8ca0b656a60000000000000000000b9442406082b9b800b97ceec54da632c0000000000000000000b18fd73c4cd4c3e00b39f065c7f0251300c53599ef3aa5d9500bfdc15ef01c5cf700c38e0f3e2e33e7300bf25c7d9d5aadba00c1b7daa71f3289800bd1e3982b524fa700bf8e571cf2b543a00b9a2d7d5f4843e800bbd202b89f3a25500b52ea78b21fdc6900b337abb5ed880bf00a9ae619f1e1f547⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨554,96896,0xb9302dc6eacf898000000000000000000000000000000000000b5901e41f999b16000000000000000000000000000000000000af319605a6eb9e600c14d51f7c59c15700bd00492ff6d522600bfad6050deb790a00bb3d60e41eb537a00bdddb7e167b571e00b9381360c1e71f100bbb71e7a35258f100b5c961cc27ace2200b907e7b61e7786c00b124fc2e25ee75300af576fb12a4dba400a5a8bcb8e58739d000000000000000000000000000000000000b9302dc6eacf898000000000000000000000000000000000000b5901e41f999b16000000000000000000000000000000000000af319605a6eb9e600c14d51f7c59c15700bd00492ff6d522600bfad6050deb790a00bb3d60e41eb537a00bdddb7e167b571e00b9381360c1e71f100bbb71e7a35258f100b5c961cc27ace2200b907e7b61e7786c00b124fc2e25ee75300af576fb12a4dba400a5a8bcb8e58739d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨744,96733,0xbd68f5ed6b1c35f00b915bc6371aed5600bbd182e830a17d400b7583501daf5be000bb0283df022460d00b5508b278ef70da00b7d439d5589df0d00b1d4757d2471d2500b5098f3fe39341a00abd01b46198593400ab41defc20ea82800a152103bf84de69⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨398,117405,0xb33b481ae3fa23800b34809459a1a49300b35069bd756642900af1ca4b4d31cd3900af53ae48789f56f00af730a54ea31ea642a57a9709762bd0c00a7ff25f06669dac00a95c2c19efd10e000bd6ef1a7bfb639100b7b0c4be38d204b00bb84c30fc36b39300b5b6147833235a700b95c836286f1a4600b3561ec07bba89c00b5f37773be1c2db00af86f0a4ba9893200b1a390dbd95789300a994d7d6d97835900a794eb1f9fc7e38009da3d4a032ad0ec⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,114815,0xaf3e39e26585c9400af4a61f86c6efb30000000000000000000ab33b15ed7c728900ab6f3a189d82d860000000000000000000a312af6e28863e600a53a36a38423d6500b95853c219beb0300b3963cdb3194d3800b774f08cbe8a2c900b1a4def806afcb400b557ccb2650c31700af52e0e58f9ef8c00b3023d27aff7c2d00ab9705ad58dafa200adeb3fb55204cd500a5d2de27f303bd900a3d2d95988a7f6f0099e2e2052fe20af⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,113286,0xab52923cf0c1bab000000000000000000000000000000000000a76d730a1aebca60000000000000000000000000000000000009fa5af64127ef0c00b553cb32b72366100af9052d5dab7e8b00b37599e0f81923000ada5f243748a4d500b15fea2ccef9d1a00ab5c69fa55adf3300af1005f9ffa892600a7a7d85a90d898200ab0e59fdae78ca000a1b44ac5118777300a10296598d45b3d0095c5b5e842ea770⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,112520,0xb15ca7a3cd81f4900ab98cb862d2ea4a00af81c84da274a2000a9b1acf1be9768400ad6d1e12ff4337600a766bd093a9553a00ab17b4c4ea22dcf00a39f5214054c69000a707d47a0f8fe23009d3e221c9d16fda009bebb6666e0d51100915ba383644d566⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,113119,0xa34c715f9869b6900a359231fc4a32e000a3617977a6a94da009f31db02a35df36009f6c959ce6e5bdf009f8e0c1fd4e0d3242959367806f792d9009911486a94f10c3009973c366139dd5a00ad6c018a4d4541900a7a648f1501976700ab8f454e8082ec200a5bad0bedd7df8700a972eba1a883cc300a3672794c80a4c300a711191d9461d4e009fa34820152985400a1ce11146e875370099b008bad35b7600097b9f4f0116e8f2008dc89be9136a91e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,113870,0x9f58502228c4ae8009f64d7eeb10c66d00000000000000000009b4d58b5a48b41d009b8d0b3044c01900000000000000000000932cd0cef3d7a790095533f5677b8d7100a9769c3f36fff7200a3ae214ac8c657300a798d7ed5fcb86000a1c155510b9186f00a57c3f881fb5103009f6d97cf20b1ce900a31ec46df7beca3009bb79db1367797a009f0fde9066588870095f5e0777048cf50095084c8e88fb2ba008b0a895b21720c8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨286,113859,0x9b73642602786c1000000000000000000000000000000000000978ec447d8d85990000000000000000000000000000000000008fd1d314f73660d00a58388f7f0a0246009fba31caf7d029200a3a7df40c046c62009dcfd5f81414d1d00a18d859667ecd52009b7dcb1fdf83689009f3151fc45471160097cd74da6bb4d8d009b2d3abef2bd0a40091da542b8d048b40091273f12b6118c10085f9cdf39a34036⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113794,0xa19760f8fa09eab009bcdc7ae26f01b7009fbdbf0fa3aad350099e497cf13ebbd9009da18c9f54526c700978d3ddea9df94f009b3c9deb5694b490093c84e2b90e4e930097286eddb7894cb008d60e79336c9453008d0f87dcd0b440d0081756fb7ecba212⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114415,0x9377f095e4993e300938565b13583f5e00938e60c8826c23c008f6086e8ca6c3e0008f9ec2fd58fd33a008fc1f1b94f96e740085f707c8d0c55aa00894916472c439f80089aef567ae7979b009daac2bbba881100097e2a894911b9d4009bcef4ec32f3f910095f4b57f52f7b130099aa85dcdef94bc009394535035bee320097382799788496f008fd80e04b802de400930a2948abbfdd20089ef91f8b02d6a70087e08f787327976007f057b9572d519f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114733,0x8f7f7c40b4b0d83008f8d1a7f3bf709400000000000000000008b747df8b6387eb008bb9c93cbea3ab3000000000000000000083089099004c2a800856fac737ff08e20099ad0508730592d0093e3df36691a8c10097d0467591c24090091f55e90b12a4ae0095ad26c337c33d5008f967b1722b7d42009341fb81aba59f2008be75363fed77bb008f3032b11d1a702008710d4c85a46b2a0083677fbacae1cca0073f8cb22df818ec⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114447,0x8b8bd70fb4c0303000000000000000000000000000000000000879dda436f3c1600000000000000000000000000000000000007f12eaaf8a00cbe0095a88db0c3fa313008fdec0d6bbc63720093cd084a92daf6d008df27d01d9afecb0091ad29d091f9e18008b96fe8bf9308ea008f45d5e9fd75ccd0087e23ef619f26dc008b374482f66eea10081b2fb335df1c8d00799c00b5e8868de006bb073544741db5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114399,0x91a5ae96f926136008bdb95274a775c4008fc94b7a32f8ed20089edd95909faa3c008da6552eb7e010500878cd44a9ec50f2008b36eb9dbe9ef1f0083ac3f7c50e209e008708e6e4ac78e16007b407c19f727c81006fb5f1a5350bc8400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115795,0x833fae1f63bc00f008352071d152f99f00835c6a90acf8418007dc48a155337542007f2b398357d00a2007f4f244a446736f00718c011dfc6a6b80075e440fc4f60a6e00774b771e413930b008d9b5c820d6a9aa0087cd8709839c9ee008bb5f7ab9e1cba40085d3c63be68e08f008984468024c53640083637ea955b86da008705e27568e0822007f65d51b770521a008151a57b70abbe30077804815d30f5fd0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118004,0x7f19152c752cb2f007f2863f750750a800000000000000000007979b2128a95039007b00c2c7c60414800000000000000000006d2a498ae5f1ac40071f358f1ebb4a5f00897c3f356eb5fa80083a721f1bb969a600878c6fbab3db3de0081a2cb99782a0140085562a8085e9d43007f3287a56e6ac390081c59651fe6ab9c007b2a95cf6d1def1007d408f5c599d9b300738c425881bc2d20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119669,0x79f2ad26039166a0000000000000000000000000000000000007570c145fe1a7ef000000000000000000000000000000000000693395a3177a43d008550f7ccbd94349007f74ad4f3eaeb4d00835a5301f5b1095007d6b3f8d389a5ca008126430973c8c27007b046b62d51e9a5007d8327de5d4cdcf0075e718938fb70b2007922647206c2655006f2a7aacee9873f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120892,0x81223db958a285d007b3f8f8c896a728007f26eb62f5ccd860079337029eaf9ef1007becb46081496b80075ad4aeae5f135700793a45f721d0eb9007161d350dbf10630073bd9279bee613d00656fb5d1c55b5890000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 32119135437452542345077334866217818494107024901232703608822587

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

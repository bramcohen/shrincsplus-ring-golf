import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,28⟩
def factors := Factors.ofNum 4291 5303 4473

private def p28 : Recipe := ⟨0,65537,0xcfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨50,65538,0xd716efd6b4ff72700d717ac6e5d53ea200d718284b100e69e00d754c47249f4b0b00d75aa7b6efbda8900d75e028911bc57600d7297b32342643700d758fa086eb2d9400d772c1415f41eb200d9544ca82bec30c00d549c77eeb7310a00d9bfcfd57f83d3d00d5b181fe25b163700db2404896996c0500d7187cadfc8532700db76d359119320600d7602383281654200dbcba91e00790ec00d7828808ceb158a00dbb1a254146ed3b00d169a9b74396eef00d71439791efa6a300d714f610c74ee1e00d71571ed7a0961a00d7513743cc0b91d00d7571a8871d489a00d75a755a93d338700d724edfbb3a929c00d7546cd1ee35bf800d76e340adec4d1700d5e0f8b230d2f7200d546b99cec07ef400d73c89b7f49c3ae00d5ad6b768d2acb100d79cd8b1a24aafb00d715c65066802a200d908c649fef0e7f00d75c9654aa2d35300d94295a7f9ed2dc00d77dfad24e343ef00d91b8f12e37464400d13ca6a9065f937⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨79,65538,0xd74c9b17ad09b8b00d74e49e779fbde00000000000000000000d717c0918e4605100d71f90617bbcb1e0000000000000000000d37487864daf32100d3fccb19fa236c100db5e37010bc451700d74035dbac5754a00db7560a2896347e00d752cc91db9f37000db7ce4467ff1d2900d74f7033f4a4bcf00db65d58cdf1055e00d72493332148e9900db0baad091f222000d52d746b259a97d00d5c0f5d2206483400cf0a5c0117c5e760000000000000000000d744a8868d27a2800d7465352b1b6e680000000000000000000d70eeb392e4398200d716a8d02dbe0fd0000000000000000000d34e70b50c16e1c00d3d54d60f1c5d8f00d7f53023133cc1200d739d5232f4701800d90b969966cf25e00d74ba3c1efd2aa400d9117466a27e97f00d74776e309780b600d901964bf2fb17f00d71ba011a0d75b500d780e70f494669000d51947bb095fdce00d334a7a95b58e6800cd1cd93dd563b78⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,70149,0xd5b37934b22874e000000000000000000000000000000000000d519c54c53f5ce5000000000000000000000000000000000000d14758080b2957d00db5d3e72ce40fd400d7308ed4346ffa500db3e90cac464b7b00d7115c237bb40e500db0db3a6f0237df00d5b66d83bcc581f00d9949547395213300d523b0dd7e6835500d7c9071df3396e300d1b75402ce24fe300d33322cc154185f00c9c9df1c4a31b14000000000000000000000000000000000000d59b41ec517f165000000000000000000000000000000000000d5023ba75ba7cad000000000000000000000000000000000000cff7ee4f9a77dec00d7f89314d64ed7600d724cf99503cf1000d7cdb1dc2ea855000d705494ab83d86500d78804ac431aac700d59e25684af0cf400d7273a5bf3e5c0300d50be7288b0338d00d54dae7606b8ad500d167919abf6917d00cfaa5a32ce6cc6000c90e62e757fa835⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨190,77674,0xd73e0948dac92a800d556987b73f0f4500d706ebea96fc84f00d510463d18916d700d58c498a79a55cb00d3735b76cdf06ee00d5044418027637900d18e494f285440b00d1ec7c1e8013a6100cd8144ae60c017f00cba6332536408b000c505f507b5a94b1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,83348,0xd107abc422e6d2700d10e3dcc2c57a0a00d1128e81f61435200cd9fbd84dda8ac200cdd80f7b54e61c900cdf826a3e6e8b1300c704698c28ab64400c95bb367272998a00c9d2f69c0ea7fbf00d77a7963c83d95100d3352e08e40b09d00d71d6bb3e4d275800d1c52193a0b7b6300d57ef23a4933cad00d1157f23a68aa2a00d3ae7d5ac4e821800cf0641d7b59ca1d00d141ab992ddcaa400cb0df9fb28731f200c95bdd0babeeb2d00c11244a825011b600d1062906d4ebfda00d10cbb0ede5ccbd00d1110bc4a81960600cd9c74a689c9c7700cdd4c69d010737d00cdf4ddc59309cc800c5edca5c86fe99700c9572f30b59c22200c9ce72659d1a85700d514bac6dd048a300d333a7d1055d4a800d3a384c1c0d8d7700d1c2dbe508d081200d31a9e09175429700d113fc66588fcdd00d1401b1cefcaaaf00cf049d688bad2f700cde47d98590162500cb0bb7dfefac63d00c5ef2647d49248a00c10956902b7ba9d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨408,87280,0xcd6dd185e3fa1a300cd766c2051f48010000000000000000000cb1e8dcab293eb400cb4200fa1762fc60000000000000000000c3b3784dd1553bc00c5cae136e64a0ca00d524eba3a1ea28200cfd60c02624872400d3a5c9c1e5a8b9100cf483abb03a19ca00d30d4c67cdc69c000cd7c64ea2875b0c00d123158163b04dc00cb5987f68171e6b00cdb2f1ff3a3062200c7497e27aa5e13a00c59acc8eb1c263f00bd4de3aa8f64e950000000000000000000cd6910274ae6f5300cd71a1d03b59cbd0000000000000000000cb193da45c601c200cb3c8f1ee9a193e0000000000000000000c38a3d71a12c44000c5b9a53bb51fe1f00d1adbb6348801b400cfd11c1b252687200d1370b52dae968100cf4496177c4acab00cf8ea79f66c51b600cd779482415bbf900cdb194214d38dda00cb5400b7c5efeda00cb4686ff65bc62400c740732fa4b3c3900c335a31e3fd144f00bd1f61607d32d9b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89511,0xc9ec953d03280ec000000000000000000000000000000000000c78a2ff69cf8aa7000000000000000000000000000000000000c1704d5332e17b500d19ce98f079684b00cd480bed94689f900d1220ca45ecaf1600cbbe9e34d65cde400cf686af7ed22afd00c9f5c3a4b379aa500cd79fdf5f84394300c7b2376eae2623c00cb0ce9fb776469600c354b6689703bdf00c1e81cc4a3d5e6a00b95825a327c7b9a000000000000000000000000000000000000c9e13be76658bbd000000000000000000000000000000000000c77d5c92dfdbe2b000000000000000000000000000000000000c1467a40179cc3d00cf2f68ee92f3faa00cd4238a104cc85000cdac91287c4a76e00cbb5fb4dacd5af300cd0b39a70307bb700c9ea5393a7c527900cb19f9a7688700000c7a506a5e010abd00c7947541faf8ba700c33fc3aec2d31b100bf6a8959ad612d100b91b47768cb3605⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨465,91191,0xcb9500d9641dbd300c9a630797cac16900cb18822d848bcd500c9182d7aefcf8d600c954196d064c6c900c72d3e8e10df7fd00c756c9010acc3f800c3d97dc82d2943200c3bee6e12fe838d00bf03738e41f4d9600bb8d38d431dc21000b3c235d0bb82819⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93232,0xc343473b1035e7400c34df027017b60e00c354f06e17ed2e700bf85225711c213200bfc816b8df717eb00bfee3d13f837c856eb78dd8f6d14b65600b9df371252a09f500bb3fec2df8cbc9e00cb4ff7eca23d29600c7066c8d3f39a5d00c9c155f6c24a36300c551a5a9f36984c00c90326dcf3c0aed00c359b57f30ad69900c5e1e5aa6f584a400c103393a8635f7f00c30b82cb5f5331300bb711376f64b0cc00b9a10f23fb4f48800b147399fbd3978f00c349325bfd1bbca00c353db47ee6136300c35adb8f04d303d00bf8f7a0b09df85100bfd26e6cd78ef0a00bff894c7f0553a36eb7c7bd9f0caa97000b9f1c69d093897e00bb4933f35417c6200cd5f6e0d7e148a000c70a6c10d5c3c5e00cbd603b3856b30800c556e0361ccba4a00cb0f13feced864d00c35fa0a01d933f000c7f813042f4812800c10865148244b0d00c517d2684b4e3d400bb7a5b3c519709100bbb4409e5b3806900b16002b8fd80fa5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94894,0xbf731cda12aedab00bf7ea7b4bb7c3990000000000000000000bbd45e1e9e171b400bd101d3f0f0e5800000000000000000000b542d43a4cf745c00b743c13d553041a00c78b4623717e5e700c3327f9e5dc7dc500c703e1eb3d807f400c1839aa66a40db000c52769d137d239400bf86b287d334a7e00c31459a14b6953200bd2969115d523c900bf5235ae1147cb500b7cb8a62f652b7400b7132e0774d20d400ad9b503ed1cf5130000000000000000000bf81e724841ac1000bf8d9508b548c140000000000000000000bbef447f174043b00bd1dfa918cfc2140000000000000000000b58d98a45e2211600b763ef03e39262300c99d76f5c30f77400c33c5da686b6b7300c90fd7a8d8ed10f00c190b894b1a04cc00c7350227e0abde100bf95b7baaef16e400c52111613fa9c4000bd3789bd204bcda00c161c6367c0361300b7ed78042c3554400b91fd7fdbcaa57e00af0011b2748045e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95397,0xbbb5cd911ec04e1000000000000000000000000000000000000b92f51733c7bbef000000000000000000000000000000000000b30e7061e8357f000c3c58aa7c536a2500bf5ee5b7e2c055e00c329305311c7eac00bdbad8850e4d5c300c152573ed7b6e5500bbc03c26ddab0c300bf4049985c1f39900b95676c5c77c89700bb94077ec5716b200b3e40829bef801a00b34b1e7057e70b300a9b572557316bca000000000000000000000000000000000000bbd2ec893c153bf000000000000000000000000000000000000b94b2c01ec65b46000000000000000000000000000000000000b355fd35cfa909900c5da69f14dc20de00bf717316046e14900c536dd94647165f00bdd3fa6cfb2f85200c361e952b41448200bbdda4b11a5f9e300c14f06fb671c89800b9734cb1e837ad300bda69f7712f78b400b51660dac879ced00b55a5b6ef372a5400ab2594de10a78a7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨821,95424,0xc30f8b24c62a31700bbb178a975af0b700c163ba67d079e2b00bb133a5f5d8585500bf942e0ec02a1cd00b91934a7a02805800bd7a5c80e6f7bee00b5aa40554f76bb100b9c8ddb9b7b316500b1190105808e6a600b16e1025eb4f24c00a7293c2c8646010⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨465,100894,0xb55fe365b58ec8400b56b54365a13adb00b572d7c6349258700b1a5bfdb320bf9300b1e7e6508f03a5600b306cbab46021306eab0ea02c1108fc700ad17fb1d14dc78c00ad731be11b0883300bde5648118ffc4300b94908c78034bdd00bd2c9639db331c800b78868811ee5a7200bb42d8e77e59b4700b577f648baa66d100b91d471f47c1e5600b312c12193b2dc600b544b37fa43d79f00adaae147313995600ad3405f6385ef4800a3a9edc39400e66⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101681,0xb1a995b40700d4400b1b6162f6d228370000000000000000000af0e5165847091c00af35499798b8cac0000000000000000000a79b24073932eb400a97adc98c61a0f100bb246c25ba6dca800b586c1b4f214bee00b96815d869105e500b3d01fd2dcc845100b7834f0290dbc0700b1becbb3c0e9e8500b55dae65fc6869400af4f3a70ab33d0100b1af02d8130400600ab0b3aa66d68ac900a984790400e287700a10151d99ac6e82⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,101696,0xaf096f405875df8000000000000000000000000000000000000ab6b9eb9ce16705000000000000000000000000000000000000a54f87119d4059200b761d5e7341f31100b1d556948fd8ea300b5b464408ba44eb00b11797b308b3ac900b3d821d200bae9100af0f452e323b81000b1ae3917b158d8800ab95599fd37a01d00af0a9a65d91962500a71ce667cf7642600a5c86ec31757798009d141729aff3267⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101911,0xb3b2eccbc67deab00af1db656e91598000b30b5c43243503000ad531b9362e0f0600b11f39828ab45c500ab4554c9d29889600af0033414c541aa00a7cdec0d104bcd100ab2a6f50e529d5300a30d00897208a1700a1edc9639f58da9009905b227962e991⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,103113,0xa761d8befe4a4b700a76d5bddcd1ac4500a774eb7364dac4a00a3974df1c44cb3500a3d89f84f0336c000a3fdd73e99b85af6e9bd4a6376def2a1009dfe547f37ee566009f526fc0e5f67eb00b10bfab898bd87800ab5aa8801890b2800af449f6eb13c05500a9944f3801f907f00ad54a2d446d28fe00a77a1226c2c7ff700ab247f82495b42000a50aba9941e3e8200a73d4772ce4ad09009f85663e7749336009f1885981a0ddaa009572ea2d1ebc121⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,104113,0xa3a741de59b748000a3b3d4ed71b44140000000000000000000a1022de52d9ed1400a1284adac085f340000000000000000000997e625b873a1b2009b5d53e241aa31e00ad40f5c70153c0b00a79a7b9e63dddf600ab81b5c4198549300a5db76fdfc901e500a993db3c8ba687a00a3bc9768467b5ec00a7613eb7c623fa200a141acae95c171d00a3a1ff0724d9051009beb61c1b921e2e009b73a7a0b6013cf0091d5eb0a5c83eac⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104259,0xa10570a6795ee3d0000000000000000000000000000000000009d5a50b2c3759a6000000000000000000000000000000000000973ba823e421e2300a980d9764d2119900a3e8b001ab9b3e200a7ceb373f31200e00a31b9a402053ea500a5e70a99f31ac3900a10b4593561f11900a3aed1fd650d8aa009d82d01b8735b2c00a102b356a08fecd0099090f37e1da54a0097bc975f39bcaa2008f02c35c8f48738⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104427,0xa5d409633aebcb900a1269a8900d8ccc00a518b98521d793f009f550a4afd4191c00a3260021763de6e009d3eb88a99721a5009fff42aa6f33e1d0099b90594322c027009d2322e29dd004c0093fd87a342e2f380093e4b8b62181cf50089cc8cbf3acc2a6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105154,0x995dac2a439fb9c009968784b61756ff00996facef785777b009594686a1a276a60095d08edd000028d0095f28fecb3311c9008dc7869f7684cc0009104aab0c2c2a0d00914e3570dd620f100a319c31a17bad7a009d61b5f86ecb32b00a14ec196f072c80009b94899f5dd08f6009f58fc24b570eb30099747283b384144009d2383ff06d11c3009703f750f317e1600993aa41103b18d600917cda388612ce5008ffa00faa9e77a700874fc80d202f4b8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105458,0x95a49981e32cd2d0095b099ac2579ba3000000000000000000093039bb96541ecf00932785fdce2fb7500000000000000000008b752f039656224008d6b1e06a2e98b2009f4a55cccc7ab9b00999e2eaf9a7755e009d88305bab555eb0097da2278025f43b009b96d0a92460bc20095b8d5e2b1e5dd10099619521d0aad4800933f0e8bbe63f480095a3bc6c55e4a6c008defca9b1a2d287008d56a63e7ac8ab40083b3de81e6144fa⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104903,0x91f98f60969ccee0000000000000000000000000000000000008f4dba1184f8d240000000000000000000000000000000000008900e60075b79c7009b7c9eb119f90f40095dd884d2e109b90099c64ec858e07ed00951333e66d67cd70097db899b9e633c80093024e8a62c1aa70095a2a33fca671b3008f745d52ac188500091f38c8555650cb0089efd7fa4d9df4b00891c678bafa0f6c007b705cbb30adf64⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104735,0x97ad8ad4962fa6e00930d5326744911100970035bf423c9f1009135e3af12873c300950a3e69a69821c008f1e77db6ff85200091c82cc98b1cbf3008b802a5c71621db008dec883be099e3600853cdd38966a84b008106aece4ed02d00073c16f0cc221598⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105953,0x8b0b863ae6ce924008b18c4f44055f34008b2044cb052961b0085f33f83712a06500873b11baedda7e300875b4a06846f479007b9733e010a4dc1007fe2b37a5acf66c008149adfcafba9410093dbad26189ec94008f28ca21c1bd0f2009316bebea91ec14008d4dcc5f19adede00911709673a218cb008b2560eeaed1eac008dbbf809d77c58f00876fa4e6aada2b500898f2c5b21e7d6300817de633ff8eec70077a27310039219d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107864,0x870e18670b077c400871a1ae66f2a431000000000000000000081f9f527f23b9f200833dcd35e3ae9ee00000000000000000007732b8e804fbc0b007bf1bf0c2be9e59008ff30cf1b098cce008b35071fa9a36b4008f1ed032c26cbbf0089542e5efa664bd008d18994221c94c80087221403f4d8f3d0089b997a9374afce008365c8e91e7ef6a0085abcb0e5daa803007d8a1fdb205e4ce0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109108,0x8312a64f410d3f00000000000000000000000000000000000007f178156a3c06ff000000000000000000000000000000000000733c484e368f2bc008bf7ef7eb853be500873687eda9e1b0b008b1e6396599f587008551ea79926b0030089151412900129800831c399faeb9d040085b16c211a4ee54007f53d33602170530081a85d3475877df00792985a9fce9d570000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110055,0x87f0d200fcb5f34008331034b866367a00871769ef07ef915008147d8f31e053c40085097c2c8ab1a65007f0c2a568c7690400818ec8c4dff38e3007b1d37514d30b08007d58d779cb35044006f7a1bc01bb2ff70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 425748914184401846614623226315948272550587366660172455774304034

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

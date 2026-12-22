import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,26⟩
def factors := Factors.ofNum 4259 5102 4413

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34078fafb9968f00d34078fafb9968f0000000000000000000d54078fafb9968f00d54078fafb9968f0000000000000000000d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨44,65538,0xd5d60ee1811c80a000000000000000000000000000000000000d73270676a9f747000000000000000000000000000000000000d766a54ddfa341b00d9114e8820c563c00d50996430436ee800d96ccfd7b7462f300d562a71da08318a00d9e67d5df2dfc5b00d5d690975e52a3c00db439dbec943e1c00d734133f003d48800dba704f601e417400d772c54f0bbcd1e00dbc6e2d2976efb900d315e59ccb7c8b1000000000000000000000000000000000000d71fd66b3ee2db9000000000000000000000000000000000000d7770c5f3f06cc4000000000000000000000000000000000000d7b5ba11fc8f8c500d57369fb152dbe800d5457429481904200d5efb8eb9e077ac00d5b27ecd1291f1100d74a641d55f11a100d7202733f2d843100d7b6f9159c3704100d77916158783c3e00d91d06fed85f66200d7c4d46f725de3c00d91f3564f757e3700d3296bcfd062aa6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨133,65538,0xd79ee597d7976c100d7563ba0a8d5ce600d7c3fdad38175ac00d771f79d54c7cb500d7d9f1289cb120d00d779152dce077fa00d7ce902846d140900d7575216245e46700d76fcdfbabdd52400d5857d544ce7a0900d3a3122172b649c00cfce0e6353de395⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨418,68804,0xd5fb40d369b3d1a00d700f66523fddf400d703274421c43a000d539e619fad2b6f00d5522c34253fa7300d56000ea132ad3500cfa9267e9cff84d00d1b2b8465df51cd00d315a5007cdf48900db8b7ebc4af553700d75a7b61d464d2f00db6f02ac02a0c7600d73cd4d1455ab4c00db3d81b04c3a3b800d704a5624321fa500d9e9fa10dd6626700d568c7b8edacaa300d922cdd38a69c4500d33a8a0b1c6cbcc00d3bbd8b889f515400c9d6255525b6ddd00d5f7a2c56498f0400d5fe4ebc42e0dd400d701583d1f36c9500d53721318dd997500d54f674bb84687900d55d3c01a631b3b00cf9bf2c0e4fa16d00d1ac1e6781f265f00d31258110edded100d91291e6a61093700d75839954bb7aa800d7ff0d2fee5296c00d73abd26344437a00d7bb46f7e61bd3400d702d65b409489b00d75740e8330b78800d56602d080b38a900d59798fdd2e904a00d3373d1bae6b61400d11f71c9836704e00c9b7bcfa5ebf752⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨639,75836,0xd502aaa9b6a95a400d5063c49a2582b20000000000000000000d316f83292f9f0f00d32ba602060b6d80000000000000000000cd3a212a455502300cf262f7259a64fd00db086cd4f94f5b100d5bfaf5062514dc00d9baf17d72c3ccc00d56f9d5251513f100d95489a3ed4cb7f00d508b1e28ec7f5700d7cbb1921f4bfcd00d33937239e6644d00d5c7f133e547fa500cf932d6801cd0dd00cf3aad096657ca500c71d65bae8402e30000000000000000000d3fcdf69344129900d501fbf9f74d6470000000000000000000d310e6804c6f13300d32577e50fcad1b0000000000000000000cd205be8887fb9b00cf184890594492200d7719586fe6edb600d5b982411f501f700d736b1748b2dbd300d56a4be981095cd00d5df0d458479d1600d5046ded237659300d544ad1ab9b05ef00d332f6fe66d6c7700d342cadb417fe2500cf84a73edeae92300cbadb26ace58e0100c5c61d3fd2233f2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨496,80966,0xd1ba350f6fb5cc8000000000000000000000000000000000000cfb1aced00facb3000000000000000000000000000000000000cb0b887c9df929700d90fd7d6e86528a00d3c152c24eb451e00d7a90b76827adc300d356e657630fcf500d72c6da9748eaa900d1bfb341eb1f46500d56d12e937d018f00cfceb6c98a3133500d3362c4e3c8ac1300cbc3d9e850d41a600cb8514a6a69ab2e00c3271dc36620ea9000000000000000000000000000000000000d1acd452f7a06cb000000000000000000000000000000000000cf9f9887f60110f000000000000000000000000000000000000c9d4a65ad3e3f9700d57da7023dd351b00d3b6bae724f35fe00d52bac8577e0b9e00d34e1a4673f33d200d3a9035fb8bfdbb00d1b23f552c5df0700d30399fa9faad2600cfbc3ef2fa14d8300cfbb3ce0b03f57800cb9f112359040af00c90c5bd78f7dec300c1cee669d1fbdd3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨408,85165,0xd349db7e3f070da00d16d7dce427bb7a00d1eb571ea99160400d106014e206e2d500d14570b5bf96c2400cf3811d56205e3700cf6b61e919b3edb00cd175ab58310d5200cd0d88ed2b4c2fa00c779be971a9f4f000c53c21dbf1cedac00bd9b323485cc87d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨279,88923,0xcb7a723823deee700cb857d34a05d22800cb8cbde3a91251000c7fd20495b19a0800c92610c47e8786000c93c92cd8b5ae4888c141803d31b5fb500c36c52cfa3cb39f00c3e141c85d0024100d3500127b4848b800cf0b9510eb1d18f00d1d8c3fb8f7655400cd6bbd723078c8a00d12291487a89c8a00cb91aed5e270c8d00cf23ff05958998a00c94adb2f15afb6000cb6d3a6f61d1b2700c514691e0128eaa00c366e567baadd5700bb3751b19e4c6a400cb7b61d94047ade00cb866cd5bcc5e1d00cb8dad84c57b10600c7fee753fe16e7300c926f449d00629600c93d7652dcd987e88c14725234a5678100c36e3357604e0df00c3e322501982f8300d1ac0f17352dc2200cf0c2592ae863d200d12eef24487d04000cd6c844da2a9e2e00cf763b4f7d3b99b00cb929e76fed988300cd7bbac293ce86200c94bbeb4672e59400c9e4f7d3df4311100c5155961df6a54b00c1d849d27fe9bda00bb3a5243413afbd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨387,91634,0xc7db65d3a55786e00c7e85caf3b904040000000000000000000c54c74b91cd0bf800c57b372a2e33aae0000000000000000000bf195d58de77bb300c102f55f824019d00cfbf96ce89a66c300cb602414cd2cdbd00cf31bf7de56607100c9d0646f2befb1000cd6d4a42770086800c7f1612506f885200cb6bffdd972b9ff00c59a55ca878887500c7ea67eeb4738f900c16743a72cdbdaa00c103de6c874de0900b7b0c89f2d882bb0000000000000000000c7dd5a43e6b715400c7ea56aa16d52c00000000000000000000c54db87b68b263a00c57c8d2a08301190000000000000000000bf15a0405b7b57f00c1033757d6e50da00cf1db63f11ae8a000cb619e6e11da53400cd88af672d1e26800c9d24e905c58d4e00cbd7292c8118e8f00c7f35ee65e01e8e00c9d8fe6df38c84500c59bb75d835e2b600c7424983171eb9700c167b2ea4a5b0dc00bf589d32874ea7600b78ba91067c1a82⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨471,92741,0xc52f1a18c4be9f7000000000000000000000000000000000000c1c9c45352ccfc5000000000000000000000000000000000000bbebc24218edcee00cd1b9f74259f0bf00c7bc19877c6220200cb7f9ba7106b44300c7222f4e447a6e500c9c77b53b9548ad00c5356bfde6da5a700c7c71503f621e1000c1fc403f8e6d84e00c536ed8d8c034b800bd95d8f7cecb3b400bd4d12f359da7a900b3f7145286261f0000000000000000000000000000000000000c5371f619e64ae6000000000000000000000000000000000000c1d7a6a418eb27c000000000000000000000000000000000000bd00bf8591b771d00cf3e73d8f8fdc3e00c7c736b3607c80c00cdaeb754647f70700c729659cb6283b200cbff6a88d166dc800c53d7651b656e0900c9fef7a8a2aba9f00c3052010a9dc8dc00c75d1c599de4f3100bda2c38456da39900bf75f9f71c333f100b3e730b4dbdaabd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨948,93127,0xcb8d45c342788ef00c521a0a319f874c00cb0b7228b6ef62200c3793723f1c4ae700c93b62fe91af3e000c1903c2bbd2064a00c736337b346041000bf3ffbb884fb4c900c3954231c3c51d200b9cb59a344c41fb00bbae11754a7a39a00b1368c2a95734ea⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨598,98523,0xbf05567d2146bce00bf0d4c78847a86b00bf1286f5841095d00bb4e13e63f125bb00bb7eff8e3c9d65900bb9adf5d335bab700b3ebc68819cbc1a00b5ee7573e73655600b7412801169e8b100c749701679308ad00c1c671ee55688be00c5a2daf6c72e20800c116cbf2d66ab1600c3d143925a9c32a00bf1616dcb57216f00c1ad2d85a33e09800bbac8f7e02cd1a000bf05747be74662d00b76e666e8bc597100b7289fcd057750600add8913281861cb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨330,99623,0xbb4f79a4485d5bf00bb588e39611746b0000000000000000000b7c794368efef2700b9017f7666bd2700000000000000000000b1905300deaa4d400b362d4979e37ec200c3aa167a358daed00bf20564a7ec7a3500c30c67812a6893300bd5f2e9aa86273500c12994e7ee934c100bb5ee013cfef06b00bf1794c88d67d2d00b9153f0928e1a9e00bb6f4b1e4fe056300b3e4d869355b34e00b3974fd2f57089200ab26a0c2f0afb86⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99785,0xb7bb933fb92efba000000000000000000000000000000000000b543803ee6598c0000000000000000000000000000000000000af5aca6d0b7df4f00c112cfba28c406d00bb70bacad43340100bf5a4878cb5cefd00b9c1dbd91c8ccb800bd81a69b7a887b900b7c477ba404cc1500bb6d3df3702651500b5646b218acc2cb00b7e18adaa8f3b9100b117841002b0ec100b1021f89b4cad7b00a7559847b5e6ca5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,100062,0xbd67b258b7173d600b7dda27b0c85d0500bbc39675b99867200b7222022dd1eebb00b9f35c21b8056e400b520b66886696ba00b7cfc4dbe42340500b1b365f9ed6d6c200b521870210abef800ad230ddc3b607dd00ad2fc4dc58feb9400a3657081305c2cf⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨326,101212,0xb1510942a93821200b15b40a88bb836800b161f6608154d5d00ada1c9013a690cd00addf5a6bc1650b500af013787c83008d88a7207c243a287b500a92671f56f5a3e800a9808b037af250d00b9d82f28eb88ee300b534a07b333db6700b9243e231c4ecc800b370cfce25c740a00b73c38fabbfe0ac00b16688a5ab5358e00b51bdc74e302cb300af0c58ed299425000b14e454da9940e100a9b7af04e5e694800a96b8cc122bf58400a10cd304d6e9607⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨298,102135,0xadaf0db146d5c7b00adbabeaf6f8372f0000000000000000000ab1be288cbb490400ab412acbb47ae4c0000000000000000000a3e7838b1dc616300a5abfe51a917d8f00b72df4f81656d4700b1862b819a56b1600b57309fe482546a00afcf63b3597c51700b390e7518ff6b6a00adc2e1979f48dd500b16e672bb8c138900ab59f40ef9f84ef00add24f702b83d1600a72493c0667e7a700a5fcf12aa496cab009d648db7ef16c54⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨358,102255,0xab1c1f544d416ff000000000000000000000000000000000000a79366f4f5958c7000000000000000000000000000000000000a1ac285d227bbac00b383959d224119e00adf0f8d976e071200b1dc865bdbc301900ad27b8448ffb48800b102b82546da8f600ab21d7132868b0400addd6ea54e4378b00a7bc9c705a3a88b00ab3289bd259858400a354fd285a2a59e00a349b012c30b9220099a4012bc221c07⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102461,0xaff903a27b8d67800ab40b8a6ece04da00af359ad31b707f800a97c7b0ca30dd2200ad4e4fdf6ffafdf00a771b3eca9c29c100ab2f5281106313c00a5108d46d39f5e200a77310308504aa8009f69f91bc6fce2e009f8824f40e69d0600959df9fe0d06303⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103169,0xa3b4ad5cc5f4acd00a3c133a2eff6bb000a3c98f57b4ea76700a10fdf96e46f8e700a1350bd834e289900a14a0f948a7f5bb00997213054ed6595009b89976a9a52554009bf214b0ff8300500ad4558b09fbde0c00a79c193413ee03400ab8b36abf9d0fcf00a5e348156411e2e00a9a4633d12088d000a3cf1852b172b7100a773c660382f2e300a157447b88ace6300a3b3ac1609d770b009d1a2d25e726b70009bbe40fcf14d7b1009338fe0db367930⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103439,0xa119350ba4cc2a600a12083c6436e9b600000000000000000009d762879048ee04009da439208a9e049000000000000000000097424074d9f86d2009921d8f2a75bceb00a99867755c0d38a00a5025e912887a6000a7efe1ed4e9c0d900a32f571f72e68e600a7097626dca836200a1258564225b21e00a3e22fca6cd2795009dc25ccb20b118900a1336a3793e22c7009982342137f2c1b00993ce67705b83c0008fa9c763175d916⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102895,0x9d661658101b73a00000000000000000000000000000000000099f8c460feff0e900000000000000000000000000000000000093cebf93b3e3be700a5f4f49bd764ca600a13d19e4461eeca00a531a23d63f08a8009f769dd9310e23e00a349c49457586f6009d6d308e8e4bbc000a12e5b4d1ad32c4009b1626247c2c22e009d80110f90d2eec00959a269e12b055700951b4dc27abd17b0087d655516657d33⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102836,0xa32a0e8be6d733f009d78fe3d6a2932300a16b0298f6bbe52009bbbe8907f73a06009f83fdf24d648d40099a905221a959c7009d594be03f71d1200972d53036b036f300998c5f3d7a18ec00091230d7e1b61565008d4bcc03b4cfd2a008153d6e3ddc76a5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104169,0x95a0f02d67a54e10095b496d7d0e259b0095bfb738e57d75200919f690a4efab2100930309ad604842300931c4f50b6ba75e00877f52be6fa3a0b008bbdb415ee2a4ec008d2ffc51d0f677d009f5a836aa8f13450099b3e94e945682d009d9df8df3f12e130097f4f4976e56ba7009ba99cd39bd6af10095c74c0cd15512800995fbdc0af074d400932c46855b4f08c009554e1bebb8ad0f008d5ff392f33cc2f00853c05cec8bc67c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106172,0x91b68d88f8b38f70091c8e4d3825272c00000000000000000008db7e365c08a8af008f0fc8d2d0950c500000000000000000008320bc3c92b1d690087cb987197a65b2009b7bf23b4d70a620095da2b358cebbe00099bc9f430b7390200950a5504afde00f0097be1cb8237a1170091d5144dd1243ca00956bc63a8192c49008f2fc65e2733427009176ab2384d3d8c00896b6867d0144fd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107490,0x8dcde28cb4bb62100000000000000000000000000000000000089f16e6f2a7e1c10000000000000000000000000000000000007f29bc1d2cf93d100978fb0f8213a3400091f03703b3324ef0095ce0545dc3598a0091132f0d398976c0093c999f97ea678e008ddcf8d31cd9ffe009171446447b7f07008b29e2e29a45e40008d79e97e49acbb7008512b7c9e7696990000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108578,0x9398fc9d863c24c008df99525676b6fa0091d2fb106f854e0008d1452308dde09b008fc4bb56546c8ed0089cfc42c0a3337e008d5cb6e343b701400870086093d8e09d0089363e811970b50007b63ef657c4ec290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 37180149406123776543880627181425572823198438441156498482325614501

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

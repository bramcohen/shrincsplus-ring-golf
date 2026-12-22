import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,37,28⟩
def factors := Factors.ofNum 5188 9459 5841

private def p28 : Recipe := ⟨0,65537,0xd17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨395,65538,0xd7b158e69da6b5100d7b2a94b65274fb00d7b3863a6ec11d200d7e722225e2a90300d7f1a2a8d5de83200d7f79e8b664f8a100d72aefe1af2a3df00d77fa7b02269bf900d7ada2c4fbabc1400db1c53c3642654600d7125a61854053300db6db274fd9765900d75f940e4e87b3900dbcba1ca5843b5200d7b41cbfb9e096200dd150c443abea0000d7fb6a9fb359c5700dd2c8827d24a7e600d7c9c6c4ef0b65000dba75fc4c056da600d10c633ae3d827900d7b28fc8262762500d7b3e02ceda7fce00d7b4bd1bf741ca500d7e8a1c1801e1c500d7f32247f7d20f400d7f91e2a884316300d72ca55fc26b5a100d7815d2e35aadba00d7af58430eecdd600d966c22527e15ad00d713116d4958b4100d9cdcd1e0efbf3300d76085970c6269300db227dbf4df586a00d7b553a1426143600db5e784276b3d8000d7fcea3ed54d51a00db7a15411f0ffa600d7cb7c43024c81100d9ed6bce3f9ae3e00d1196e2f195c10e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨542,65538,0xd7ab6f70480781e00d7ae10df84345e70000000000000000000d74a1997aebc25900d7559d646aa9fcf0000000000000000000d3474c2dfc3635b00d3f2fd915a2b89c00dbf2f971ecb30c000d7c3c917cb43f7000dd00919d88883db00d7cbed9cb69600000dbf3d4bbaa4395800d7afdd168495e9d00dbb9acc8688ef3300d75d0497c9df61600db2ca59a462259000d53798922c9b76e00d533fb8a273c1fa00cd1bc1d627935af0000000000000000000d7ae087b969c2c600d7b0abb6ecff75f0000000000000000000d74c3f2c302b7da00d757caa9401ffb80000000000000000000d34a797c627915700d3f6b1a10ff893e00db3f144eb8a833900d7c64f8474b89fc00db48d015a9dc23e00d7ce96921d1394f00db40fea80d3142900d7b27927645632400db1c8a06679ce7500d75f36bda724f8e00d98320daf57b3c800d5399bd65996b1100d379d4bf16559d900cbcbf964d178daf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨330,71836,0xd5ea36164b383b0000000000000000000000000000000000000d52405d42df170e000000000000000000000000000000000000cfea0974cdb3f0d00dbaf07af54bffdf00d77469b9100233e00db7d3cdccc2eebb00d743554020945cd00db35ee2f82442db00d5ee19d23aa33d800d9b6eea0c80456b00d5308d8d79b1a8500d7bd3e38e78727f00d174b9ee436932d00d14cc218da4b7a500c7a6362cdc94127000000000000000000000000000000000000d5edceea3a32905000000000000000000000000000000000000d5253a7cda4fd1e000000000000000000000000000000000000cfdb26f71ab8f0d00db1634cfa411a7300d77781294d3f08a00d9ede3588386d2200d745f34f0bd950800d992d4635ec6d5200d5f1b83eb1036d000d91ea10e458abbd00d531d2f37980f9b00d72372be543665700d16de15d0e3605f00cfa02a3d48a750200c77a6917ccd035d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨435,79133,0xd93aa973787f91c00d596c880bb7abed00d7f88efc9fdc69700d53c199d766b2e300d76bf4d808316ea00d3a0fd12c3c067a00d5bf233cb5a7ae600d1a7d625e0cbce200d37354f99ffeaf200cd5d91a0b8ba74f00cb6c16f4dc7760c00c34583f65af29fa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨469,84798,0xd112787259e8b7b00d119d9293fb86b700d11eb19d608003a00cd906a56fadb8c400cdcc5937bfbfc5800cdee7f615dc57d048c5a2150dbbc2cc000c928515ce096d1700c9948782c2926a200d7a5c8fe89109d300d35661c6e76867600d737d81cf2540ee00d1eacf01423a0b600d596b98ad157e5c00d121feba3d7be0600d3b5e4a8bc1137d00cf02156beeb70ca00d12b82126a2c74200c9d6c174b5c800c00c7d23bd03d2af7a00bf67943247e01d400d113043ab10112a00d11a64f196d0c6500d11f3d65b7985e800cd918e4f6e0482700cdcd7d3032e8bb900cdefa359d0ee73348c5aacb452c141b500c929b8c80f42c4700c995eeedf13e5d200d71361afe81dc2900d356f33fc03152500d5996f99369c9d300d1eba586891624d00d50c3dc36fb84d500d1228a8294943b400d3234b75274f1bf00cf02a768284b87a00cf9542d166cd83e00c9d828dfe473f3b00c735bab0c274a3700bf6b9a0e52dffa6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨561,88833,0xcd629e25648ddad00cd6bc7879460a610000000000000000000cb012e070e9803400cb253871f2944c60000000000000000000c33bee16e662a8500c5723e6302b8a0c00d5311f643710b2e00cfe651acfc532f600d3ae58d479f23f400cf4bc06b75ba83200d30ab1f734689ea00cd72250e009bd4800d11425d1e82728b00cb3d30589f4431800cd7fede97e25fb600c71218eef3cecf900c510f61f296f7d000bb911ef8b7fa9ba0000000000000000000cd63fc06a0886c900cd6d28a452f92030000000000000000000cb025a8ad88425e00cb2670a9e2b1b5a0000000000000000000c33fd2b4ad2b5b900c5744b445bd125700d38fbb681dbfbee00cfe800a3f2f779d00d31b8282934ab4900cf4cedc93480b7600d160d56f83e2a7500cd73885e86290d900cf6fe8c6503cddb00cb3e6ffdcf157c000cd02671568bd39f00c713414017bfbcc00c36fe7516a7e28e00bb904769398dc85⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨604,91066,0xc9bfc731330b991000000000000000000000000000000000000c74f4e715342684000000000000000000000000000000000000bffe4b2b90d4a8e00d1920b6f41fe0f900cd3d30c318d01e200d114a2851094a7f00cba5f19e8156d7d00cf4df1dcd905c9e00c9c90124033736b00cd50a2832f3243100c77643eef70ff5200c9c191458ec616200c30637841f031c100c131824c118e1d200b788a52def5ed3a000000000000000000000000000000000000c9c23a3192ab6ec000000000000000000000000000000000000c75140dc6198e2e000000000000000000000000000000000000c1015d5ea20fabb00d107d10223c7c4800cd3eda721b0c55b00cf6d26592d2f5e300cba82dd5e42854900cdba81baf2319c800c9cb7af042810d200cbc110f3c0f538500c7784e0ae06c4b400c92ed45aa8a820200c307915dd359c9000bf9ebd15b922b9800b77c48e2a6d20a0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨649,92604,0xcd49fd9fefef44b00c98c48471aaba6f00cbc056308d2b44400c9020d78e139de700cb086958cf75a0500c70d856f4869acb00c9005c5031274eb00c394cf5b1642ba400c5383aa6d6713a300bd8f866820c5c0f00bb9c8dcf20ec65900b32759198236a97⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨471,94504,0xc3124752da90fdf00c31bd0def11ce0b00c3221468c45830700bf3920a4050934e00bf725ec2283b44600bf92fc798b61a5948b713f4d2f09bd2d00b95fb1bbc0235f100b9db5ebd0b8980500cb2cbdc42c6024500c5d357a95ebc16600c98c1c53c12c16300c5278549b4e24f400c7bf21e2cbfdb9b00c32658e3a2e355000c59337a7240027300bfa7aee7c6b15a300c1a60b4809bf30800bb1387c4be2e9c900b912b743b6e20f000af8b84cb8c7ae6000c3177825639cb0300c32101b17a2892e00c327453b4d63e2a00bf41fa1500e750700bf7b383324195ff00bf9bd5ea873fc1148b7418abccb6e19900b96e67945b90e1c00b9ea1495a6f703000cd6ccd905df3ff200c5da7bae1b6c70f00cbe07cbc786a02700c52c29c2ad9855300cb0f304951c0cee00c32b89b62bef07200c7e91b99f6634f800bfb08858c28f75c00c3fff1df3a12b2500bb1ae2b10be55de00bb4d3bdd5b6ee6500afad22e4a64557f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨828,96104,0xbf2bdeb211265f400bf35d9d7b8af6a40000000000000000000bb64607bd64403e00bba3aa66070ec250000000000000000000b39caed95a8affa00b5c1af42a671c1300c750bd9a38577de00c303d0398ba62f700c5b45b88ae91d3200c14325982c4131500c3e58a3fe6b2acf00bf3ccf8967e4e8100c1b872c8d6f450b00bbcdec9af5b289600bdfdabf137f8a4100b747c2e6532a0a300b54790bf005916500abd3a853ea4f7810000000000000000000bf382b0522dc3b800bf4244e564e2fb00000000000000000000bb79dac83170f3300bbb9da517e139cd0000000000000000000b50b0138bdeebc900b5f11a741d6eddb00c998787d7a27e1000c30c4713a859ee500c908a7541200a9800c14e49848f64b8c00c7267bad69a776100bf494f868af28c800c50b227e177f05c00bbe48fc68daf34700c1351e7cb8f669700b760db71b6c4acc00b78d574c2fe410500ad24607416e8fe5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨931,96633,0xbb50bc4eb7f472d000000000000000000000000000000000000b7b80f9372fa8c7000000000000000000000000000000000000b149f600d9d84be00c36fe98d2edb5f600bf1b3450359430600c1daf6ea19929b100bd5f55da8a1de9000c108719d0e9c1c700bb596cc594a6cbf00bde4ff39d62a52800b7f7a103ae3341400bb219684e1e4bc400b341b550ab10eaf00b174028cab2db7700a7cc6bd0744017d000000000000000000000000000000000000bb67aa13caf273f000000000000000000000000000000000000b7e210cac6a9cb3000000000000000000000000000000000000b1b31623d2f33ca00c5be484509be8a200bf2a6633b9be46b00c52011a953aa8ef00bd73a35ef2469ff00c340c6108b20cd600bb70985992850bf00c126275bd00883300b9119e2bc7927a300bd5f461ce022fd500b374845de5299cb00b3c340b7b2044c700a93785486709b1a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1103,96726,0xc1e5b3c1d44eaae00bb4cdf6a4743d5c00c139213848a1b5800b99f355255fa41f00bf5b7cf5aa330da00b79b6b183c5721d00bd3a2b19ecdc42900b52774f9a1e9a0a00b9641f97194a8fc00af576384730149e00afbad512f26a46300a5204f5275166e0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨632,115301,0xb57df9efbef634900b58cc4815f0d65300b5967b6a5c5beb500b1736649aa1867400b1b66cebbb1928400b1dc9dad04f229e48a938f677c3417c100ab7cf72c08397b200ad01cd37790633e00bf9ba50e5bf6e5a00b9ed399b786be5900bdbd15946671ee200b7febd28f85af3900bb9a55087eedcf500b59d19bb0daa3f800b932a5e287b3db400b1f4d9a76dfc03a00b519eaec7de9a4a00ad2b005793f5b8700ab51e9b901f7a2200a161820d46da595⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,112807,0xb1955fb035aff1700b1a3d983b4e2a2a0000000000000000000ada7f8260ec6fad00adf274b7e548a320000000000000000000a5b378d0aeb818c00a7d8137b2b35d8100bb96db9469990fb00b5e4cb5b5ef22e100b9c1b11948ac91700b5010456be2a09900b7aaf6c7d2ed02e00b1adf5af1f5093000b54ee499e71ab7900af1216e4eb349b200b157cbab033db3b00a95be66ac2b0c5000a77611704fc04fa009d8c4e65f7be216⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,111228,0xadc3e4fa945fcd0000000000000000000000000000000000000ab047a4989ae57a000000000000000000000000000000000000a34ceb44a625fc400b7a55a2871413d800b1f5928967ac02400b5d90ff04cce7ed00b10eacbe760781500b3cae59765197b200add00810e02186c00b17114731957a4800ab2a003584c497800ad84c630b66e0c600a54a7711dc0cbc100a39f0e07b2d2fb5009977cf6b6bde00d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨347,110547,0xb3c5bbf5e644da800af0cb5dd46a203200b300070af73fe5000ad236af3077a10a00aff1a5a4761812400a9f26ae69183a0a00ad8a542cfe3b99200a72eeaa180b992200a9851f0293a6719009ff8222500ee97c009f91bd27a1b81380095312a257e8c3a9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,111342,0xa5dff3b25d87d7500a5f196c6fbf047e00a5fd2c272d9d53a00a1ccac697d55c6a00a3112bc813aaf5900a32993d11eecefb48994d305f3d9f4a9009bb5e5f59e9918a009d28fa69366dbd100afeed3f426d008000ab21c078176278f00af142c0ab2339a000a935cfed01eb77000ad069ad33c68c2300a7028838ca9c87b00a98e7270010af4700a339109896ea76900a561004e4fd47f9009d58bb8a89dc8ce009b76d3dc29492130091892f20046f620⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,112325,0xa1ffd6db5f786e700a308d54ed8b1aa700000000000000000009f020b0ed133611009f311545146eb2f000000000000000000095f60a671526ad8009912c6bed0fd17900ad0863be1789a2300a7322d04e6f1a2500ab24e8c9231635d00a5453205c36815500a915da00af1119d00a30f0dbebdf905a00a5adbe4368d2df2009f5080b2d1a0d6b00a1a763ac495d2df00999416aba599ebe0097c1e5cd7ba0830008dcdacf37933cbd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,112517,0x9f1b1b8594063420000000000000000000000000000000000009b3aa7731ab44410000000000000000000000000000000000009387b9d4ab6801100a91a9a97ff3ad0f00a344edb1594b86e00a739283b72d2c5d00a159c5b1d79f22f00a52ac330930de79009f22ae2b913031400a1d4f2d94947cbd009b698dc7bd275f0009ddd1f296849893009583efb15ab55a30093fcd37e67574190089bcc942549fb0e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112616,0xa531c1bc4a19669009f5cf9f380dbedf00a3526614b2641f5009d72dc2ea00173a00a141c5a774da90e009b35b60771d211a009df14d04eb4fca800976da99a7c3b5980099de445d79c45c000912b13238366d35008fdae0fd8d02f9e008554c441ae2393a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113357,0x972c0d3cc62fe050097368b3a7fa3cbb00973d8bb954683c80093212a3ebd0d01b009353097ebfd4d2500936f3b15dcc442c0089b7e1decca164d008d1a491112b67c1008d709e3fba9165a00a1487c6ee5d3fda009b75e629206c2aa009f6807a8ae97744009988559d77d315a009d5045c302f04610097422ec543917fa0099f540fbdea03e0009380f2fd6f4226a0095b8c0ce691ea71008da75fd27c0a74b008bb07149f054e800081dfda6f4b878bc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113764,0x9340e8868907e4900934bae5e79367e000000000000000000008f47cafdae43b59008f7fd49418f5d35000000000000000000087462c6a08590ab00896b8ad4c8a9e30009d575e2bc1242150097863dbec54149c009b77c2799c7c7da00959978866f7170c009960e75ac2d7b6500935318582484d9400970ed87293eb2cd008fa4a4aef747ca900930b9f0987a64ed008b017f9135427870089112e0db5331d2007f253bbf65ae8c8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113233,0x8f5c8d3a43926fb0000000000000000000000000000000000008b8409a74c7a5cc00000000000000000000000000000000000083a48bd58b5d53a00996316edbe08e22009393bcbdbd2bbd1009786a69cc4673bc0091aaa728b218493009572c89a41669c5008f65a29eec292ef009321f79c06dbbb9008bbc9eb01fe268d008f26deb59f000af0085d8c5d9cc8835900839371d4b5cf6470075363bc2501bdfd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112879,0x956c2c0409ff49b008f9e1c90f8a89420093914f9231cbc48008db618d5933622000917bd64d3377a98008b6bdcb04fbeb4e008f23236e5b8f3450087a5bff606af69e008b0f21759f55e72007ffa692cbb4dcd90079eb375cbc7c28d006d16514d6417234⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113859,0x87383f0b294189d00874911d32ae637d0087529856a188a680081f51febfe53202008342690a219566a008365c84c0bc0f8500773dee83553d43d007b7fdc0e117ceab007d06836c7369e300091717f9039b7030008ba29ad0e5e1547008f91742928fc3960089b286329d2b60f008d6f9af3319655c00875915e45d873b0008b068fdeca8067c00837c20f8f52e27400858f9d4929d86c9007d303def4d40440007119d06ba99f1e100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115536,0x8326f25888ba4df0083357b5c12356a700000000000000000007dd71d7dd7ae4e2007f30c232cefcc23000000000000000000071def591ec9ada500778bd2f2c14a78d008d66f081f33de950087941803362fdd8008b7fdc67da67cb500859c2d92730450900895916e858fc92800833f1e77963863f0085ea853c6b1a595007f5b69b79133c2500819979f828541c2007939d4266f62d000000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116606,0x7f1ae6ba08baaa900000000000000000000000000000000000079f26d61bed080f0000000000000000000000000000000000006dede348666085f0089524e9fb7b1b4100837b594bd71a6890087669f4a94adf2c00817f81582a1d76100853fdc0eb6bd315007f25ec12779005d0081c6a635961eeae007b37c8db8cbabb6007d89a2eeee71f820073d932d2854537b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117365,0x853938d97df3e75007f5e3b2c5a40a6800834977bed6bd4ab007d5ed804fd2409e008121e75c77476c5007b06fc9887b4e9d007d8f1bad9a713ca0075f24c49eb0d2f8007939c6e91c08e71006b27373d2e17fb40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 41212824145662463048081076233100443686194375172521729847020596

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

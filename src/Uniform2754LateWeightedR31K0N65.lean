import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,31⟩
def factors := Factors.ofNum 4268 5156 4429

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨49,65538,0xd5d2e47fb5e91e900d5d3a2e32a553820000000000000000000d72e2664a3d9ad700d730ba70a8d06690000000000000000000d7502955e5b115c00d763f92b627758c00d90fefbbb57295800d50842704e730e200d96af9a8acf8e3e00d560df2ddd5e08500d9e3fe6c944352300d5d42499078b5b500db41db27ec71dba00d7325d483e6e3aa00dba447f88eb3fd600d770192c8e90e8f00dbc1a4f260a8c2600d301491f9d08c500000000000000000000d7213159c2d62b200d721a92e1b7cb4b0000000000000000000d776052eab0c62c00d779440acc4bf550000000000000000000d79e97948b7343d00d7b787f307c3d5b00d5757684cd917d100d54790ef26cd19f00d5f2726ab4db99f00d5b54dc45509ff000d74c2c9c99c0b4600d721fad1b25767a00d7b933bb9547e0600d77b5346ac61e1900d91e29f9dcb0e7400d7c6cb3c818703700d91ea63ebc1ec2500d3157a834a08ed4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨62,65538,0xd735c957b1493c9000000000000000000000000000000000000d7163967a308aeb000000000000000000000000000000000000d5154a3ceec560e00db33022ac16933500d71a3e35d50933a00db4de9bd532a19200d73105c0eb6a73900db5d53bce6d94ad00d736be2ecc3d56000db537597cce71e600d71a87a4755429d00db0cedd7ceb7d3400d54026be5ba9d0800d735dce273880f400cf738904956d394000000000000000000000000000000000000d77fb773e7f8d15000000000000000000000000000000000000d7582e42b6e48cf000000000000000000000000000000000000d553741a242439400d7aab0d6418b8d500d75ddf797874b1e00d7d0b3953cbb13000d77a06c8646040d00d7e6e4c0461b61400d780eba7ada696500d7da3ddc135b0b700d75d99bec69c10a00d777009fead4c5800d589682c0f76c6a00d39b50887e7112300cfbc7d438743081⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,68868,0xd7c59c2b8a3123100d7619318799d14500d7a66aff8da2be600d7438545c9f4acf00d76f2cc640231b800d70a9b2f6af361c00d71e02d98cc3de300d57242f39e1517f00d55730e8e90d52c00d331856deef804f00d10e777bb19bf7700cb8097c569fe34d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,75860,0xd50307ebb731c7a00d507bf7daf8f03b00d50ad896a999c5000d30aad3355c921200d324daeeba7c4cd00d333c57ced8877200cbea19980a95c4700cf28c747b9d6d6700cf875acd14cd11e00db0e42d26ba267600d5c975fc753fc5600d9c41435080655c00d576f44c384f0d400d95a67465f5aa1f00d50cf4ebab7429f00d7d09536cd5561f00d33d3c9b3b2480d00d5cb6492c6dafd300cfc13c74124901c00cfa4392c8ca280500c7199716ac99e6200d50147b2a5ad5be00d505ff449e0a98000d509185d981559400d3085c8c65c25e400d3228a47ca7589e00d33174d5fd81b4200cbd811fd9d5bfb900cf2445611e8864400cf82d8e6797e9fa00d77dc15e8951e9700d5c6b49b80b19ae00d7407eab4f8197100d574a9b9a9f09a900d5ec99c847204cc00d50b34b299efbe300d54bd26eef6789500d33aebf44b1dbde00d349413102d590b00cfbcba8d76fa8f900cd1972072115af200c70a4d714775bbe⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨499,80841,0xd1bef100f02f5b300d1c6bb22ed6f4190000000000000000000cfaa4b50ee8871900cfd1230cb0d77c80000000000000000000c98ccf968343f4e00cb8fe729f4e1b5100d9144f83ae1c96000d3c8ce26894cf8200d7b0c572263f43f00d35d7c218ba7dd300d7338c25b1c48b500d1cc1df308ed8a700d57b93328052d5500cfeabe985f5b65a00d3518e5052aee2500cd19473d5c3f7ef00cb8d32d8a15809f00c35ee36ddd7ce870000000000000000000d1b80c97313add800d1bfcc5bb5d89a50000000000000000000cfa151e97967f5c00cfc7fa21da7185c0000000000000000000c96b6101abea36700cb7dcc73be9584900d58803ff7f85d3600d3c2f6e4c36860800d5344bc771b2a9d00d358c8aa4e6248900d3b776ac63ab21300d1c5281c068afe500d31075a517b71dc00cfe17787171927a00cfe69247b1805ca00cd0fcd1f9c8941400c914ced22b9e4d200c3211c8c6628d1c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,84387,0xcf5b12e651739e6000000000000000000000000000000000000cd3ba6b9de8b2f2000000000000000000000000000000000000c758a705f3f118f00d5e207b44fac3e200d1880ef7c183b8200d568d91508308e300d11dd233830a66800d3e4ed158009e2600cf60244a2d9563100d3167a4932bd76100cd547034b1f970c00cfba579f1ca515000c930b305ab07f2100c7ee6628daf06c900bf6ea3d95925af4000000000000000000000000000000000000cf5156903b3dfae000000000000000000000000000000000000cd2f59c568bc171000000000000000000000000000000000000c72f72f3995f92e00d356f23e3abf3f700d17f86cf159f7dc00d301f01b44b146300d1170ca0f4ba03300d15bc6a04d4c28000cf5657fee6779d100cf91a58b3583c4300cd47d7c1b22588e00cd40e1e20101aa200c919bd23274bc1c00c55acad2d93ba2f00bf2434dcb801f8c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨427,87457,0xd10b4661d68380400cf225dc40492bc900cf832734ad5974a00cd9433db965140b00cdeff67a89df25e00cbcf435ead7372200cd0a6888800bb8400c98af3cc511ba1500c977f3b9e29626e00c3ea8c61086bd5b00c19374ca21e5f3d00b9f219ab98c010d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨291,90532,0xc90c37025f2684a00c914695211459ad00c919cb6e721ef1e00c559ba2ffc5c8b000c59193755b8e3fa00c5b165d92f75e0580bd95e4db2750f4000bfd449e97569e9700c136121a905598100cff94aba853debe00cb8f7b97a7b4b7600cf5cba17e85c6e200cb09f365974a92000cda284bcdbf992a00c91d76544167ee900cb9850075af6d6800c5c597415d26adc00c7e785e007a770a00c16489cccb8624200bfbb7a2b49423e000b774315e1e2ac9100c90ce10cdb876ff00c915135c8da686200c91a7578ee7fdd400c55af2ca3c48d0900c592cc0f9b7a85200c5b29e736f6225d80bd9d33173007f6600bfd6b4a2363ee3d00c1374776f0c015300cf442a1476d618c00cb9051dc2b46c3c00cdc2328045ec5aa00cb0a83f355624b200cd0f889f23c238300c91e205ebdc8d9e00cb0b9c20b21073400c5c6cfdb9d12f3400c746e172818135300c165bf292bf0a1600bf2659d9859863400b777d40cc2543b7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,92857,0xc545b48526e079f00c54f08d453b4ed00000000000000000000c1b67814de9be2d00c1f77104eb7e7400000000000000000000bb64912e88059b500bd480f634a936d500cd4139d1298065d00c7f6b23db6c057000cbb08d12c438d0200c74640fc0edd7c500c9fb274d298eb3d00c555871c15780d900c7ed69ab50fa5cc00c3115bd471faa5e00c540b318d0383bc00bdc9dd4693f519200bd420ca9647b58d00b503765dcf97b9e0000000000000000000c54e08979eab7ad00c55760d56f26f200000000000000000000c1c5369893109c700c303244c2f0dd680000000000000000000bb77fffac31a15a00bd57eac9a3279dc00cf6aca6c59ff23200c900fe3a554762000cde88553d1dcaa000c74da42d163e84700cd1e636182c7a5700c55de1cb01f62b500cb16a0fbcdea60f00c318cf91c4ed8b600c76a3245662982900bdd9f2fe26a608000bf6bb88ccf9bceb00b3ff012d4b797ea⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨807,93728,0xc193c3744fb78d7000000000000000000000000000000000000bf27ca0ff210803000000000000000000000000000000000000b9314d90f4a698100c988502e78f1ca000c531c841f049de300c9062f15315313200c38a6d7d1b07d9400c7327d580f959b200c19c99d7defe54600c52c4360ea223cc00bf4a4412f9e66b500c18f278f8d2f76c00b9fbe682843571c00b990282dcf790c300b10ff7660d57ac6000000000000000000000000000000000000c1a945e6d6fb946000000000000000000000000000000000000bf3cc9cb83d07cb000000000000000000000000000000000000b95ff501ffa0a8900cbbb138e7c5813400c53f76008082b0800cb281beccf54f2f00c39cdb6baf88d4700c95a25d01499d6d00c1b23f71724f6d000c7531d98d46dead00bf5facd0744d01300c3c2cd8e00543af00bb19a8400aa98d900bbc3ef60bcf195d00b162e06ea7f731e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨897,93961,0xc90bde269d3f89400c18c0c54b8288dd00c7651a78cc8230000bffff60535d721000c59f9e572dc35f000bf0cf2c4969003400c391f177213f80400bba9d85beb3db8700c10009138cb191100b731ea865b4e62f00b7e7e68e4c58ff600ad815dbb3c23248⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨533,99199,0xbb5d559f184033b00bb6819f8b0c0b3200bb6f2c43662d55a00b7ba3295209b9d200b7fb940660814d100b9106a654725f8780b1403fd22aa0bc900b34018d22ada9ef00b3a2c5a5428b60b00c3c30481db9f95000bf34d42f5e66b5d00c31cb043b5c9a0c00bd7829bf44e4a8300c139c07e14de84b00bb73fd9a5cc13ff00bf1f183da27505600b91c3c3d96f7e7100bb5aa4b0c831bba00b3df297afd2a00e00b377fb2eaa76ff400ab1df25add298f9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100122,0xb7bb91d792748e000b7c7c1698022c010000000000000000000b5298d35867e06100b55115871778b880000000000000000000adf64835f88781500afc2cc8870e513f00c11eeb8c73de74900bb8269170f919d300bf6790ecd8c3e6d00b9d4054cd7933c500bd8c299a301d89200b7d03cea772284400bb716dfb5c114d700b56b5e3882d14bb00b7df82f102ed44c00b1373c885a061d500aff2b66ee7254b600a761cc69cea01d4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨377,100232,0xb5219b6ac6e94bb000000000000000000000000000000000000b1a081a36b3a9fb000000000000000000000000000000000000abab5da3fd2bf6100bd6d624eb01e91000b7e8082de871ec000bbca21f7a87ec7f00b7281e1b2126cce00b9faf5f1edc528b00b527858b496636f00b7dc04c96b9358400b1cc06b05ef4c7c00b5351d521a8be3900ad5dfd1e792aac800ad360fec156b91200a38f36534555c84⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,100536,0xb9d7c8178a0e97700b537d4f1830e1f400b9268d72810b42500b37892cce2f4d5500b7434e8a3c60ee600b1734252ab6856400b5290fa351b1aab00af137553130e95700b16ba135a52881300a9616194a43696800a963637230593ac009f9457cf3b238be⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨320,101766,0xada8a7b08e0c40900adb5cadce11271b00adbe6bb2e03d57100ab014ebe253bf1600ab284254a6b296300ab3e7401634a6b980a3510d9082d690200a55d8c0bfcd5a3f00a5caf04ed33014c00b730d2fcc34e98000b18c9298371cc2b00b576ed100491d8000afd68d25e5915ee00b392113b38efb0d00adc44c9058df97400b1642e76cab15a300ab4c896479ced3100ad9901cc7e343f100a706f1930a9b50c00a5a2aa162a994b3009d29db2fb2b4383⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,102772,0xab0a12fd11e50b900ab117d784ac6b550000000000000000000a75620b381fb70100a784bd638556c4f0000000000000000000a1197054ba9be5700a1f216913af677900b37eda08f335ec300adec415c194942600b1d311bfa69de9d00ad21fb7b822c84300aff3a6c4bcb44c900ab16a70dfdd4acd00adc2552587e56e100a7a3bee3907210000ab180c7712dae0f00a357b3d5541fdd300a31fa798f36db5e009985606a3533a13⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,102941,0xa757e96b212def1000000000000000000000000000000000000a3ddaab8eaecf470000000000000000000000000000000000009de4ddba9ceca7b00afe1db40415018600ab336698126867c00af25f7f203eb06c00a96ac3a8b7b48a700ad3bf07832c46ca00a75f0cb85644d8b00ab1f84cab99b32d00a50844c01a9d45c00a7695859dbb8e82009f872e1db9bc013009f6a05a81a2f3e60095c3742cd374b06⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨414,103156,0xad33d10767f7d5100a785225899e2d8700ab769029b07c96500a5c9c8c2b62796000a990592a6a1b13600a3b73aac7e25dc200a7663efd9a909d900a13d73d20c68d5a00a3aca45bda25426009b95cc7ef30073f009ba9cb2ce1a078f0091dbe54a8ea3a6b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,104190,0x9ff92a41125152000a1045a941d8617300a109753183120e4009d2e4059aab8cee009d5b2420079ba5c009d74b7fb4d546548095982d5669199e100979bb065ad1636800990ca74a0c304a000a98baab67c8e0c300a3ed3ec537edc3a00a7db8858c57db1a00a31df395df5216e00a5f29d2c3ce11b900a10cef619f758d300a3b0f7535691d98009d84f304407793c009fec00acc6f9cc100993317d3990536600990670371115e51008f6d3f812f27e7f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,104925,0x9d402d251806e97009d48fb61d3f9b2300000000000000000009998f393f7c37f30099cf20c12a93da00000000000000000000935b468429da93500952c5811c7e521100a5f138f24d6f13d00a132f73a0f860fb00a5294df2137c46a009f62a755d10bda900a33843922b6e693009d4f1c7f37e00c500a11537a7ed84c1e0099f326cb3d20469009d56558a5a29bfd00959a0370264555500956f9e0cf45a002008be8014b0374e6a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨316,104838,0x99a3b9fdf5b4aa500000000000000000000000000000000000097222c2c8cba57c00000000000000000000000000000000000091300a1d24cadae00a33aeea5c66b5d1009d828dc648c235c00a179a3cf5a07178009bc090c5913cfc1009f8faef37d71f8f0099ac44d29838cc5009d6764c856df31200974005daca5645b0099c1daa6e574d260091dfbb4592a6a5a0091da3b5952137510089210aa13107d5e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104859,0x9f965bbbc6ca6fa0099eef125f58a692009de6e105395f00600991eda7cd7e00d7009d00ce753e74a4a0097103b2793e9c970099c76133fdde390009388480be45d99400971090751cfab57008f00ef0f7dd3e6d008f1af82efc47d1e008522140261729f3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105446,0x93323ff49d026a700933b78e61b4ba72009341a079472dd6d008f6ad672090c8ef008fa0571afed6836008fbe961c42a48060087555d7361e8c950089d2c09c51fe59e008b338b55cccd003009bf84c584e387f9009731e9f5a90b587009b2aff3cfa110b800955e0ac64a31cec009935c629875c58b009345b3de686ebad009709fea29ea3c42008fd1983668cc5ee00932a33ed01286ed008b6295c585a13f600899cf717976bcb1007d6ac5f200d6b39⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106048,0x8f6220c4399365a008f6c8c37bce5a2500000000000000000008baa47044c13482008bea684b2bdb1ff00000000000000000008331957b36102500085ebff3b3bcc35a009923b3ff45be5ca009360a26493fe2b400975813399f5c91800919198dd847a15d009563603f9cd0707008f73b1a986e6a4c009333c6ae7f0687e008d0a360cb40cd8e008f659e92d714301008776754882113ec008306589c5d9006c0075e4aa578976dcc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106337,0x8b98fa8a7b90d7000000000000000000000000000000000000087f744011b3a0470000000000000000000000000000000000007f34663593d84e500954dbf6952fe0ac008f92f7e942aab3a00938835409dea781008dc9002f25992990091926c7cceebc5c008ba26987626422c008f56c83811d6aaf00891d3c35e316f00008b77a3c2696cee50083200b29823f0180079d4287f00023cd00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107323,0x9176af2d21cbc43008bc2a73e4734a18008fb284fff891a980089f697136738159008db20c96ddbf0640087b9fdc50cf6409008b5c01ed8b2bf7a008509412db1c40ab00874061675bd64ec007b666a83bfc95b20000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109910,0x83758f46acfa386008389fed1843381600839590ef4699629007f1175261f104bf007f6bd55ea0581c9007f9853c3cfa3a570071badfb58909c6b00770ec8bb081b733007772b23b6e58fb6008d8fb00af0640e60087dbeb081d00787008bc0efd65e0c2c60085fe2de97f410c00089a6462cf7c151900839d7342b61ae4e00872d467ef054116007fb46faaf9c1e4d00818833426353f8f0077adc37cafa78d80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113355,0x7f4abf623307582007f5c41139df35b2000000000000000000079bb7a57f47d3ec007b314bf826d124600000000000000000006d4d976407e5ca4007317395f298a53e0089861b3934971e50083ca676fafadd0a0087a743479281e580081d873f46797ddf00857c3a26b528190007f67dbd39acccda008303eaad03ce80e007b64bf2fc7bd4d7007d6d256df1c652c0073bb28a86d30b9e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116080,0x7b22bd04200f65e00000000000000000000000000000000000075a78c4630859ad0000000000000000000000000000000000006957fd2f0b000ea008562732db1f9ca3007f9c387717811f30083772566ab968e5007d9d854869eaf9600814754e095fdd09007b2f939b123768e007db5d4f1f4c850800771c03beb65fde00079455887eaa5d88006f4dce56c02a9d30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118046,0x8132c6ddf808a86007b6225af255d8d5007f3ece57c0e5f9000795c09d9fcfb9c8007d0f4151c233b250075ecf0258f80cec00795d4f1ac644ac70071918363c2f8e060073ed9e48591544f00659b3b1f9f66bef0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1364071735545887107183666585099121531392544758236041543834426590

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

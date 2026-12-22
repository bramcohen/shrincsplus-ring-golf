import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,32⟩
def factors := Factors.ofNum 5056 8982 5674

private def p32 : Recipe := ⟨0,65537,0xd1609e00b05b7d000d11a18008d15fda00d3609e00b05b7d000d31a18008d15fda00d5609e00b05b7d000d51a18008d15fda00d7609e00b05b7d000d71a18008d15fda00d9609e00b05b7d000d91a18008d15fda00db609e00b05b7d000d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨373,65538,0xd79d042d05b780300d79e439b173160400d79f1565f5aef6300d7d3123dd1dd48a00d7dd0b30799ae9e00d7e2b9d30053b2d00d726c6c718c548400d77738e86d1e54000d7a2e2653499a8300db0d96aea56aa7600d7043646196df3500db5b4d3f6a37a3d00d74e0f87d95671300dbb5ac6fc066d4100d79fa45417051d300dd090bc9f0e07b400d7e654e2233d81900dd224ba08d0987200d7bd9b1c5435ff100dba33f67444ddf000cfdf836e638962500d79dad5fee03db400d79eeccdff7dbb500d79fbe98ddfb51500d7d3e4be740816c00d7ddddb11bc5b8100d7e38c53a27e80e00d727ba12d3d349500d7782c34282c55100d7a3d5b0efa7a9500d942fc35f1cddba00d70498cfed4e92b00d9a068a079074aa00d74e9233b112db200db069d7d03cf5a800d7a04d86ff5178500db3e46b3060037000d7e72762c5684fa00db5a9c086123d7400d7be8e680f4400200d9cf775d23d989800cfee75a28cb3288⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨513,65538,0xd799be6c7c9ddf900d79c40269460b940000000000000000000d73d6a1fd2cd4d200d748706092181240000000000000000000d33409b25affdcd00d3da6f3690dd30500dbdb5d02da84f9300d7aeb2e3daa7fd800dbea017ddaa5f4100d7b78e0932fb14a00dbde98ccd6898d900d79df6b13e8408800dba813f608e242100d74f86ab0fb834200db20bcc42485f3700d529370cc1d974e00d50e8cd5c79125f00cbdef2d02fd7d970000000000000000000d79b1dd24da67ee00d79da086cf4500a0000000000000000000d73e74ba529515b00d7497f3323a3bd40000000000000000000d33467765b7bbdf00d3db17eb03f137c00db209c6a5350cce00d7b010d5747f12500db2a1b2d7bb92df00d7b8fd34cdd25ef00db23cd91bda9e1600d79f57bc144c98500db03604a1c3db8b00d750982b00d506f00d960fbc46cddb9b00d529a25580b729b00d33acdff634cacf00cb7a86702d1b842⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,71790,0xd5d32ba331d5ad9000000000000000000000000000000000000d514e156dfd1700000000000000000000000000000000000000cfbc275f07015d900db9ae774054f7d700d7631c496525fc200db6b9936b777b0400d73469417086fcf00db277e5fe1f11df00d5d6e565941c50800d9a17febf47701500d520e963ee9bd5100d7a38dadeb863a900d158fb44d459f3000d1173d4f29fc94500c7534348241858a000000000000000000000000000000000000d5d4762efe85e18000000000000000000000000000000000000d5148ff85ffe695000000000000000000000000000000000000cfaa720a014a54d00d9f7a88f049c48600d764a4434ab5b2600d9bf455f9b0419600d7359cc6e15696800d96cb4bc3cbd4f600d5d832e7c08256700d902eab4f3ac90900d520a05136db42c00d704e00fb2f708d00d15053b77c42ff900cf4bca88288d3eb00c72c1532401ac9e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨405,79233,0xd91b1796de2c2a000d57f293801ff84900d7c5251887a90e700d5290642bd450b000d745c26ec1ad83100d385c7c2fba3e8300d58d7ec74cae68a00d187788bf849e2900d34463286b66a7c00cd31d446c751cd200cb15c984065738c00c1ec905ee201c8c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨485,85062,0xcff65dd2df117a800d10214638b2079400d1069be7542346a00cd6544c9c9a3ee300cd9ca007de59c0300cdbc2a9c8366b4442c54c5325ced0f6f00c7f8cb8bf343f5100c95b11b3b1331b300d78864ec5739d5900d33e1c798cba06900d720eebe323a43e00d1c5d63276f8a4200d5764a43cd64aaa00d109b1df8fa286300d38e137c244c60e00cdd02e73620ce3c00d108421bd86300b00c995024abb53a4500c76529ceabb918e00bf0a833af28ae4500cff6eca0b71574000d1025bca772276100d106e34e402543600cd65d8326196da600cd9d3370764cac600cdbcbe051b59a0742c5509c13ab9fc2e00c7fa2882c376cf400c95bc02f194c88300d5e6a79c91c564700d33e673d0f2dfb600d568586e6eebec600d1c644481f2648b00d3d509032c2fdc500d109f9467ba483000d1f75ab0de07e9c00cdd0c1dbf9ffcff00cf5464ae389d24d00c995b0c6236d11600c5c34203d2f21e600bf0b9da82326da3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨588,89255,0xcd3ced4b990091a00cd455dce19e2d1a0000000000000000000c9beeb54099e9ac00cb003e889c0e9490000000000000000000c1eba16ddf0d1f500c5339db928bdb0900d516d314e6e005800cfbb84a26c1515800d386f1c6c7d07f100cf2c7f1ee767b4900d1e0245b371cb4200cd4b3b50219022300cfea136198533e300cb1610068eb1b7f00cd4bba36a643cdb00c5ce02d4dabb99e00c39a4247ca307b500bb2c688ab391d650000000000000000000cd3d92ca54bc4fc00cd4604f3887db9d0000000000000000000c9bfe7611318eab00cb00c277cefa55a0000000000000000000c1edadd501b15bf00c534178cd716c5200d35afa38efaf1d400cfbc5cbe1229f5100d1e95d2c853cfbf00cf2d13b7f2ddde900d12dc9a9bd029ec00cd4be3958b82a3400cf364d64cdcafae00cb1697b5a627fd700cba8dbd2c7a5a3a00c5ce9d8cbdf87f800c306f6e3ef58e7b00bb2aa8b03443a98⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨625,91595,0xc986f2bcf3b3ebc000000000000000000000000000000000000c71d3550af5aef8000000000000000000000000000000000000bf8861927fd4a0200d167a35aa6b78da00cd1b0977105f42a00cfeb7eaead89ef800cb758ca2c2ff98c00cf25aa420bf603300c98f4b3afa987a500cd23badd055004000c7401d345a6034b00c97c0ca6568d0c000c1abc313143992a00bfc8350b5de778400b7150069f3c3709000000000000000000000000000000000000c987f8eaf12dbb3000000000000000000000000000000000000c71dda99139acb7000000000000000000000000000000000000bf884bd878af3c700cfc05d884d18bd500cd1bd29264a835500cf3431b84d6946400cb7690d82287a7b00cd71c3c1966e1ee00c99054ac5d8100b00cb71e33147892f000c740cd24128593a00c7e705c8565ab9900c1abc6761e0f1a000bf26030fb6e48bf00b71298225299b3d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,93190,0xcd121c893898df500c9586235a9a2bcd00cb71c09e44fafa400c7bcb8eb3b6d96f00c9af9496931576300c5c9e8ea2f441b600c79c13e720f0ed300c34f24b8caf82e500c3e7dc243da0dec00bd2c9de5f8667e500bb17e8a8358705400b17e648b04c501f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨485,95153,0xc1c4736cbc0347a00c1d4a78d67d1ff600c1df4bec8764a2c00bdf1081be28def900bf27e83e7e297ef00bf42e90010ed96742b57f9302642dfbb00b902bed2564f0ae00b95fcdaf1ae65f900c9ffb5caa88fd2f00c58c6abbedeee0200c94e3d3acdb1bcd00c3f09f0268f719500c7749bf146ca87f00c1e68c0521edc9800c5495558f75745a00bf540b9661af35900c148ca1b93f61b500b998c1795b0f25100b76fe2006dc929c00adff345cc5246fa00c1cbe96f8880c3800c1dc1d90344f7b400c1e6c1ef53e21ea00bdfd7a7b4eadf6100bf2e216e343982400bf49222fc6fd99c42b5bbc36f7f1931300b90c51c2138743a00b969609ed81e98700cd3123bfa11403b00c591a309a64c4dd00cb8e9f66317109700c3f75df1b517fae00c9bc623b30bd6b400c1ee0207ee6b45600c788c599aa7c45300bf5a44c617bf38e00c3881f8a03e673600b9a2546918475de00b9b6bf3922eef9800af10f6c3fc65f72⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨768,96852,0xbddfd0613c9cd8000bdf075583deabde0000000000000000000bb109dc2d6b25d100bb44274b2a305c30000000000000000000b31a2cb0385cba800b543aac1f200a3b00c717279b801ab9f00c1ad50742c8b40a00c5665f9cfe3920c00c1081acb2365dd600c389193c0dfa8e600bdfc11c81f2468a00c15cbdd911aa54500bb6698105392c3400bd826e01f0b5e3f00b5dd7026245eff100b3b0cea3efc26c600ab2ecd2410006400000000000000000000bdf0eb7d82cca2000bf00de4fdf4f29f0000000000000000000bb1f162b320bffc00bb531f6d827148c0000000000000000000b374852b5dd5de500b56186d5ccfccdd00c94ced6ca437dfe00c1b965617ae8bed00c7ab67e7ebf181f00c10ffbe1157a0ad00c5d4d1e86f6be1d00bf06bb9394ed24b00c39feb2af1e173a00bb75e13fa44ead200bfccddd2b063ed700b5fd1a40036e64500b70216b8f1f0c7f00ab720c4dbd1d284⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨886,97487,0xbb053a73a93cac9000000000000000000000000000000000000b7478777b46e968000000000000000000000000000000000000afbcf9a689fe5ee00c328617e1036af800bdc68ad6e89eed700c17aa3bfdf91f7400bd1690f251c086900bf9f1bfe97f81b500bb0c506030799e600bd7422888803d4500b77a662e252abc400b9abf6a6a86449000b1c715931cdfc4800afe4a40db6f380100a721ca411201b2b000000000000000000000000000000000000bb14a0021f63dd0000000000000000000000000000000000000b762d7f6fa5b543000000000000000000000000000000000000b126173e178139b00c56178c5a8b638200bddb99ba167373300c3c3936ac552c5400bd2478fc3074d3200c1ef1213129e16200bb1be13385c825a00bfbbd16f74b711400b796ced57e0c0be00bbfe6699a2b41a600b302f676999663400b320ff73cda0a3d00a77d69246e361d5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1081,97636,0xc1751356a8e9ec400bb0056060fbd03400bfdbcea103781bf00b93b7ce26443efb00bf03da7e4e72b9900b731a49d80f672b00bbcb7227508109000b3a655d09ca218700b7f614d68f6566100adc6443ae9daf2900af12d91ea1f561200a350bab253f8428⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨643,114804,0xb501edf6fdad4d400b50c19b50555ab000b512c7c5450d77e00afea627f2219e0600b122b0acdcce1b700b13c9d385fabe3b42a7764b02c0c75df00a9e06a27e67273800ab46ff431d45a3900bf1648f66f87f9c00b94f1c3608a82fb00bd2d9e54c74790200b75b5ae5ca343dc00bb15813ad67cd6200b51754d34bceae500b79acda289b7e1e00b14d10889e8adf400b36f8e89e36d79b00ab7c1cf9d0071aa00a98ac1b1df3cfa4009f9683a7fc91e01⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,112931,0xb10c5e3068a440d00b116366cf94e2880000000000000000000ad1153930f71c0600ad43558637438e40000000000000000000a501524b973ff3f00a724a313dcbcaf800bb10cbbbe16bc8000b545d551b2e47b100b92cc3b8e9b29ed00b358341b225ae2b00b71bc12152f714700b11d170d4322f6600b3b7c0e01781d5b00ad64bc0b53515e100afb8379cdfc07d800a7b3d75535a3f1700a5af8358de3b772009bc55c67a2fbe8c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,111609,0xad252f23690fe1d000000000000000000000000000000000000a949b2a14862484000000000000000000000000000000000000a185b98695fbc2500b71607b20c8043900b14b56a577fc7aa00b536b6cf59403af00af63926c9449b8500b32af8e0a5bcdcc00ad2d52adf3d3f7e00afdace6c3ba06df00a97b8174b7312f900abe8fa40c03cc4100a394206de18d46f00a1d889d552c5a9a0097a34e6920517d4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨364,111030,0xb325b245f9ac32b00ad5c0379ce774d200b149a5c65168d9400ab76fb982a998fc00af3d94e29eb9ce500a93cd2dd7e2279000abf0a7f9233bb5e00a5789e572b5467800a7de633fcfa82f8009f240d7949273e0009dbd305aa4e808800933c95f9987b7fb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,111891,0xa5299174a7af2c100a534c7820680ba300a53c2479e3505ca00a11530e2e757d8700a14a7279272045600a168cab47fcd295429769bca9709df500099f153d4d91cf23009b531218f903d7e00af39d56fe625b1800a96f7305d3e77f600ad5c2e3b080a59700a7860c290ba263b00ab47d2bcbff0bb300a54128b13d7238200a7e98960c04c46e00a17c0c257ca09be00a3a27981f63cfde009b8a66878a0640e00998a4ed9b2de3eb008f95d65d9aa306c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,112957,0xa135b0e1c4141f200a140d95f69eea3300000000000000000009d2db37b0b8759b009d67731373d467d0000000000000000000950b63eb61fdbae0097324db6963a87d00ab484f25f5f424500a57bd1e2429e93f00a9693a10268d8f800a39025860f59b4800a752ef7a826b9e300a148a38becb6e5800a501b37733195da009d8e0bddf883f42009feb63f1241767e0097c72ed75f8490d0095d28d42ae09a0c008bd5c353be5c464⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,113232,0x9d4e6718bddac5e0000000000000000000000000000000000009967f8b18a62342000000000000000000000000000000000000919c1c91170eb0200a7570126bd1adf900a189be4bceb8d7c00a57932686c17093009f9f4907043c61700a363ae8952ceff3009d57b6e0e43008a00a112692d6c067b90099a0c7c71a20642009d0f3c359cc12c30093aa0231d8c6f3e0093031cf82484c100087b9b7fcbff01c1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨336,113385,0xa36a6dbecfe3c09009d9cc6067d0008000a18de8d239ce6cd009bb29b997677ff1009f75dec959b94ae0099653b6fee047c6009d1bfb8b3c8cc3500959a345b815b7cd0099094b18b708506008f3758baa03e9f7008dec7d530cc574e008350fb1dba71df2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,114445,0x954cd28a84fa50700955976a59e20415009561c40759621c900912eb8c5c798be8009168ba2c29eb899009189c728737d4c242878aa1b7fd64177008b0b6157b2a2f20008b6bc2817e53766009f800114aae36e60099b0251f29568d1009da0517c9ccb7870097bffb666988170009b7e6e5df95e3470095676c097d5215400991655445c8579200919ec0322dd1b400093d1765c5dc8323008ba6beafe58d9360089b85651a54580b007fb8738d8deb7ef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,115427,0x9159b07190863b90091663548c24515100000000000000000008d4a788288ed2f3008d896f210884be30000000000000000000852697cd006cb7b00874bc9171f05c2f009b8e2c12bcb64f80095bb4419fe0ddf40099acb48b39cab0d0093c8e03321db05800978978c1b33681f00916ef2eab9d25eb009524d42acbf7f99008db383a2dc20f010091120cd0399f5b20087eaee8f334722a008706d6f3660b9f1007d00b8cd03ded42⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨276,115519,0x8d75876fb422c3c000000000000000000000000000000000000898ba5653c9624500000000000000000000000000000000000081c7bf97348a6fd00979d8cf302df3f50091c97574b8a0b190095bdd80b0d86902008fd902ef31865bd00939c3b1a1c15ad4008d7ff2c9ac0e4930091382c6b71e46e90089c9a9a4320b599008d2fb8a7545f3400083cfcbaa59aece40083256fa029edac70077e6dfb91172c54⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115501,0x93b3a9dafe4433c008ddec783569b73e0091d5aa69d536b15008bef0d722b38741008fb188c2966c30b00898ff5cf30e357e008d43f3df4efd9760085c4d9550ffd35700892ade6eeb502c4007f59242c464faf5007f0d8dea4e2253700736783e90ff9b8d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116162,0x857acffd76872840085885cac5d49307008591677f82d2b8500815df187a662f5c00819bb4edbe946200081be9f706e013250077ebb3741f31a6b007b41c8225b216af007ba56990ca318c6008fc919ace65f67c0089f525d4745f7a0008de86c5345d023f0089000d3c38ad005008bbb459cad3f6c8008597647293d216600893f9543e9f1fed0081d490dbc26f87b00850c6f3104b1533007be49a44a9dcd550079dd23229c96312006ff751344daa5b4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116506,0x818d41f03db331800819af9c1fd77fa000000000000000000007d848b64ac5ee91007dc951fba52bc3d0000000000000000000756677158c800be0077996d4219864da008bd38f1e8130a390085fff6be295d1ba0089f3296264b5182008505c46d12da6510087c7ec1900728e70081a46beaa815d9d008552e709f9cad3f007df684e4c418ce5008140f9b85d10824007923be7b5032a25007729ede74098216006d30aeaeb6426a7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115919,0x7da84a602e176e100000000000000000000000000000000000079c5abae7e55aa600000000000000000000000000000000000071c956b8744a1db0087da5d111570acb008303dc5813f19ee0085fd593a8a4341e00810bc4ea4ec84f40083d67f5f545460a007db3b05adf3f10d008164d25fe669fb3007b053a48c1a4593007d5d44a64da6f4b00750853ce3d3bac90071af96334ecbad0006328994b2f62ed5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115506,0x83de851e2dc657f007f063644888d1f40083017814cdb0eba007d0ea838c2ea358007fdabfe17bddffa0079b4d7c7a5d4d44007d6159838ab9e460075e8877df54eef800793d95f015d92ef006f127ae1a9c94c00067e7a3b00fd2c070059f6d0e977504ce⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116444,0x75718afa9dc3545007585bd9554c1d4d0075912d323fa1abe00711e235c76d142e0071715cc7b84f39e00719a55d65e739ed006557cf3f48c286800699fe731e84cf44006b1c77340f7aeab007fde49decb16c6f007b052b6e47eecb5007dfbc820fd04a4f007908b2cfbb4c65c007bc5473099ee4c5007598f8032a33e7e00793a9cf5e0003f60071b4385183f49010073ccc0fa5122539006b49b34535d0fca005f077c1c901189c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118086,0x71593bbf884bc8c00716a8b79023145900000000000000000006d0984b7ca29932006d59557e2cf285900000000000000000006102f8d0ced2e2b0065acddc51b7e91f007bca917fd69e29e0075f1c99401af5290079df899869f96a80073f022d8d26c29a0077a4a4e07eecabc00717605244837ed7007522d8b83618e98006d8a8693ab3dc6d006fd4595958b088c0067541277c09aa810000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119130,0x6d47dfbb3b844b20000000000000000000000000000000000006916a895a0598ef0000000000000000000000000000000000005d0b0b3482748590077ab34ed93075820071cdf9ccef09fd50075bb03e18dc9c1a006fc891e6c1ef6a9007381bf2f23b5259006d54e46ac280bed00710aee486b2af7d00695e8048370fe6d006bbf97adc00082a0063005993223a81f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119868,0x738752316450d5f006da60852305ce55007192d22033c18b9006b9d79c04be7b82006f5a3e8503c7bf600692e296ee0e43de006bd0aeed09044330065157f7a52535670067637c67734230500593f3ea46bd290e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 76039047470817599362225898764099949387299826978896175897913

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,29⟩
def factors := Factors.ofNum 5247 9686 5916

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53034380049d1d000000000000000000000000000000000000d73034380049d1d000000000000000000000000000000000000d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨492,65538,0xd7521f9b58c8c6800d72adbf0a8ef1de00d7c34415aa1ac9000d78ef331ba95c3e00d92c953dc754abf00d9085e8336348aa00d98e877abd91a9600d95903a9d1521fc00db00d2bc80b1ae400d99996e8972843400d9ef3ba93955c5e00d1f31ca319d2bc2⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨357,65538,0xd9457cce17cf18600d947d3862450e5a00d9495cbed6f025300d90bf0105ae99d600d91822714ebcadb00d91f15880a237a300d31a78ebdb1541500d576d84277feb4e00d5f5a2d6cde0e5200dd4cf80ad12584f00d931db1a45f782300dd6835e3e348b0800d94883937e075ea00dd74f7cb760288b00d94a68a506234a900dd627499739f09f00d9237e7a344442400dd06b21523b2bca00d7219de142372bd00d7007e201078f0100cd4bf585a2cac5700d94685707e60d8b00d948dc288ae2a5e00d94a65613d81e5800d90ceefd8e3853b00d919215e820b64100d92014753d7230800d32086831cde79e00d579df0e18e351200d5f8a9a26ec581700dbb2c66ad8a69ae00d932bcf51a9711600dbd70b6440490ba00d9497dd28f4663600dbe8971c2d5347500d94b71476cb50ae00dbd1b0a5998e17e00d9247d676792f8900db590d7264f520f00d723214712a97a100d53ece8e0af470f00cd5303c61095511⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨316,69699,0xd798a22d839ac2f00d79cd7d1eefd0460000000000000000000d5e7347d33b78f700d7026934595ec620000000000000000000cfc0cf81a1fcb7300d1e7723c725980d00dd4d4cf63046a0700d923072fd01d48700dd305464acb067800d9053e6797e5bfd00dd007fc787c7e6a00d79fbb062454b1300db79c33e0d1ae4800d70c0806f0b5f8800d98f4c2c6c7707400d35e94ee79073f000d1beb0e5009c57300c952b08be1206c70000000000000000000d79b487f03ae66000d79f8132bfc51a80000000000000000000d5ea701193272c100d70411368bde7ea0000000000000000000cfc26b1c7b1720600d1e92eb04fb9d3700dbb7ade0eb128b600d924ce1d4a76a7c00db92ca3b6a2c26300d906e0e864c983400db5498298b694e700d7a2667c9ff9dc700d9f808940c81aae00d70db6852a0ab2000d90b3010642e43d00d35fbc2f8ee883600d1236dd8455d4ba00c93b4e9b62bce8a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨299,77638,0xd56e262602f54c5000000000000000000000000000000000000d3715dc77d57e53000000000000000000000000000000000000cd7b5af60afe14100db985ac8def916900d75711ff5a2df6400db4c31bac5a62fa00d71078b0708b89600d9e82137dc23a9e00d57234403f8001d00d931b0dd66cb38b00d3886411283caa800d704f1511f30f4900cf67386881a3a5800cdefbb8328491b100c544639e54d2e40000000000000000000000000000000000000d5710544a16fdf9000000000000000000000000000000000000d3735d19b9e7e39000000000000000000000000000000000000cd7507a57c79d6800db0f5654863b40e00d75a17b3181d89900d9bb6bcebfd40be00d712ccbd0303a7f00d94702f865607f600d57519525cb65d700d79c04947c931c700d38a7fc692f7cbf00d561aacab64f88200cf64a8c7c80345900cd499155cdb941400c52f0dce42bd735⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨465,83625,0xd7edabd45f9845200d530646ea0e3aba00d77501bcb30e79100d3bbd0437d0ad6b00d5f360cc301d08b00d30bfb22c666f2b00d516b3b6e0b433600cfdfb89ef345df000d18e16d3e0d6ea100cb210e8e12ebe0a00c93fae7df932d5200bfe432e41558cf1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨518,88476,0xcf36d7c831f07d300cf40536065808b300cf468dc04f021a000cb8bd70b46c7ad300cbcfacf23c5d7b400cbf653cce5ab50944c366e292ba3458500c5f01ce3d92f98d00c7518938c1881cd00d715bd72431f40800d1bb66389a8b6fd00d587ebe7c2be7f600d12de55d559d47c00d3e07f92439c35e00cf4acbfcec5217600d1db1c7fdd01ae700cd076d5c292f66700cf1615af244b99400c7884c5c13f06c400c57a44da27890d900bd1566e3b9e43e300cf397be2541f6ff00cf42f77a87af7de00cf4931da71310cc00cb90d675fce096600cbd4ac5cf27664800cbfb53379bc439d44c384d5ad715779300c5f9dec139e0b6a00c7566a2771e0aba00d7090037c0cd68100d1be7b6ed7b0c3600d5783f527ecdc7600d1300f273e1e23900d3cfbd4cd9249ea00cf4d70170e810a100d1cf66339559f7300cd09ed11843bdb000cf161df12b5b33f00c78d2d4ac448fb200c572ebd0d6506cb00bd21e339f93ebbb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,92066,0xcb6c98d1a38994e00cb77671a6515ad30000000000000000000c7d5fb502fa5b6a00c9117be08771bb50000000000000000000c10c0b727cb195100c33674d04cfed0800d365c5592ee70d700cf1903074c57f9a00d1e4e3878ec479700cd6ecafa778078200d11cc4b2eb6e9d000cb7eec68e9c135900cf126aff0504d4d00c92b273ad69548300cb56443c6d34dbd00c3ca2cc68350c6400c1ba306383e747d00b93c3ca157b1acd0000000000000000000cb7312e0fd1788f00cb7df0cc41980d80000000000000000000c7e17417b171dc400c9176b8d6dfeab30000000000000000000c1274b40162dd4e00c342e7fe1607ddf00d3565289c93d03200cf1d2775fb3bc9800d1d2e8f41e78dbf00cd74746aae5db6100d113800f6ef566900cb8580c1a8a586e00cf0bb7e922eea9500c93137730655ec100cb52c2dff8423e900c3d78b63a53eee200c1b4f87d99a037200b94a4e3c01bb091⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨629,93896,0xc7ac2cc0c6b58dd000000000000000000000000000000000000c52706cc022ea4b000000000000000000000000000000000000bdac6c861208c4d00cfabcb279a5b5a100cb4d4980128478300cf1c94a3a19abdc00c9ab1c6724971d600cd48a6025d4f81300c7b636266fe518900cb39a3f3c76802500c54e9e09de0a5e800c786f94a1b2255c00bfb68aed104ad0600bdee40fe06b0c7700b532cd8ed10c883000000000000000000000000000000000000c7b847691fd8f3d000000000000000000000000000000000000c531dfd5e1335c2000000000000000000000000000000000000bdd9a5588af1e7800cf99e4f690f26f800cb552c54aa589df00cf1263b643553b200c9b5c87509728e400cd3e389bec306f800c7c271241df9fec00cb31ed81d432ce000c559e699763296800c781eb162f68acb00bfce658a1657f6700bdea5f62d2e31ec00b5499e08592cc3c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨844,94889,0xcf9f9e71470968700c792e62441dae0600cf1154870a27e1000c5ff2c6359a92c400cd367e2a7eade5600c502259fc5720e100cb1f63870f8772600c175f814bfea8ec00c74ae95423a9a9f00bb81acc96b41d8f00bd8efe5dff5035a00b1243e7282e3632⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1180,95903,0xc1019ca9054c55e00c10abf2b825ccf400c110bf09480c44a00bd27ad8e736f7d400bd5c8f3bb6cf22300bd7ab0d11aa2f6344b53ac5208a4bb1b00b75d911a28abcc500b7d4f48914e4eb000c9258344571ebb000c3c55c8ec62c6cf00c77d0ff08a9c3ae00c31a66cb5ec6a1e00c5a7aab6903b62100c114d56963b7d5900c37a5f17728c24300bd8dcf949123d3500bf9306f321b7f0b00b90f02ce35cdf9d00b729cab566e52a000ada505537387e2200c1019ca9054c55e00c10abf2b825ccf400c110bf09480c44a00bd27ad8e736f7d400bd5c8f3bb6cf22300bd7ab0d11aa2f6344b53ac5208a4bb1b00b75d911a28abcc500b7d4f48914e4eb000c9258344571ebb000c3c55c8ec62c6cf00c77d0ff08a9c3ae00c31a66cb5ec6a1e00c5a7aab6903b62100c114d56963b7d5900c37a5f17728c24300bd8dcf949123d3500bf9306f321b7f0b00b90f02ce35cdf9d00b729cab566e52a000ada505537387e22⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨501,96721,0xbd1a147ba5d62b300bd2385a7fa0f2510000000000000000000b954aaf1c6a2b7600b98fa5fb207ed990000000000000000000b1ae88f31dc248700b3b966091a0175f00c54012142ad46ac00bfec9298b81d5cf00c39c6beba18fb4d00bf30b7228f74e5d00c1c92e876e9926d00bd2a1b9fb934d6a00bf9ff0f8fcd566900b9b7036cbc49d7500bbea98720bfba4100b540ffc564c63a100b352a2d86d5174b00a9d73e9cfad3b9a0000000000000000000bd1a147ba5d62b300bd2385a7fa0f2510000000000000000000b954aaf1c6a2b7600b98fa5fb207ed990000000000000000000b1ae88f31dc248700b3b966091a0175f00c54012142ad46ac00bfec9298b81d5cf00c39c6beba18fb4d00bf30b7228f74e5d00c1c92e876e9926d00bd2a1b9fb934d6a00bf9ff0f8fcd566900b9b7036cbc49d7500bbea98720bfba4100b540ffc564c63a100b352a2d86d5174b00a9d73e9cfad3b9a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨556,96711,0xb93eec83de795cc000000000000000000000000000000000000b5a6d16510f0db5000000000000000000000000000000000000af4a05f81429dc500c15acc2ebfc97d400bd0adc88cb5577300bfbfb9ce81aeb4500bb4b4ecc303ab4100bdf3b958509b39600b9471e6b4f80f7b00bbcd65595f2d82500b5e27e6f3534b2600b91750b9ae1c7ed00b138deeceecd2e500af745545c9ea62200a5d18d2c5132efc000000000000000000000000000000000000b93eec83de795cc000000000000000000000000000000000000b5a6d16510f0db5000000000000000000000000000000000000af4a05f81429dc500c15acc2ebfc97d400bd0adc88cb5577300bfbfb9ce81aeb4500bb4b4ecc303ab4100bdf3b958509b39600b9471e6b4f80f7b00bbcd65595f2d82500b5e27e6f3534b2600b91750b9ae1c7ed00b138deeceecd2e500af745545c9ea62200a5d18d2c5132efc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨736,96550,0xbd79f80967a8d7300b9230dbd0ab5e6500bbe883a3266216b00b7699c36c7f3f6c00bb1024565fc29ac00b56301daa17e77b00b7ef1649f0da01d00b1f196f7b380a0300b51ae707a7eadfc00abf682002304d6200ab60769e752b7c400a17753837f9260b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨396,116656,0xb349697fc83e41200b3569d9fb0b4d0000b35f4997cd2e63a00af2d71e0f8b916d00af672d1e5aa785800af881220b53698844a59e26de4a7988600a914496a265f44300a977eb8ca1a08d700bd7668a4fdd740200b7bc840a745aeb400bb8f55a733726a400b5c52f604e8af0200b968dda45178f9b00b365320b09601c300b7051737bb2567400af9cf1cc5930e9000b1bd35f41940a2200a9b4e5841be864000a7bd5d2af50c678009dd307e30d0ee0d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,114172,0xaf4f3234014835f00af5bd9cbd8779ed0000000000000000000ab48a30244923de00ab87509e60934880000000000000000000a32e04f2599bc9c00a5553f252101b2f00b962ca429876abf00b3a53c7c60d9cff00b782933509971fa00b1b7373f32411d300b566fbc1fbb5b6200af64b1847e5522100b31011953c35f1200abb13439b53eadd00af063d367bc43fb00a5f9be4016b662100a50204bf4315f47009b0d806add7905c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,112691,0xab6752948076d2f000000000000000000000000000000000000a788c852c34412f0000000000000000000000000000000000009fd1203ab542dab00b5613b3750aff6700afa2b9bdec8ffaa00b386920a4c2bdb400adbc04de0f5ef0500b17271c5a3ebb1900ab71a16a584213300af20c0a1866bd4c00a7c68044682845400ab2250be7aeee9800a1dbab6a32dc54100a11f2b48023134f0095fdbe7638476d9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,111955,0xb16d76d9996fda200abaf1aec676bf1400af9690677a31ac400a9cbfc383a6404300ad834fc54d8e34200a77f7486ec40e3800ab2b13d847faf7e00a3c0d432701391900a71d3c6d1f857f3009d5ff46cafe35b6009d130f12e23aa3500918f2af17ac1db1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,112569,0xa36637ea2c1344800a373c99203edbbc00a37cb2f7d17ca91009f4d8f5f478ae27009f8d06f95dcb447009fb130a2d02add54495c6a7e45c83eb600992ff42d014f50600999ce76675ea53c00ad808913559235e00a7c0ca1b6ca0a3d00aba800dc0b9f07a00a5d9436235dabf200a98c729a6fda74b00a382c544dca547300a7264c06a85130e009fc823375d4073100a1f8b687af559c40099df950fcccd3e00097f572460990094008f0549ee7da5ab4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,113325,0x9f75bcd03d8d943009f83329ed32579200000000000000000009b6e896ef3ca115009bb39dac130782600000000000000000009354606177845d300957b28b8a67699c00a98eb854ed84f2500a3cc8e4ef30ffc900a7b567c4ee9944000a1e3ca16131649f00a59968d4a74d11c009f8c9866736091900a337402f2c345f1009be1c6e8513a54b009f2ac57d6622bb8009717b1040de23eb00952c7cfaa9f5f18008b3220dda71b5f1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨287,113318,0x9b95ffaad7d239d00000000000000000000000000000000000097b9318383a753700000000000000000000000000000000000091086b7ead01eb000a59f989664ce8e3009fdd0639fb289e000a3c8e62c7809df6009df7212fa01de7300a1af345565008c4009ba13bddea61822009f4dc929e4e477e0097fd6f80d573904009b4cfbdd27b50cc00930a23b038a0ccf0091516d345bebaa600872476a90eddcc8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113259,0xa1b82a28e33ada3009bf5e0eaf656a5c009fe41045a835c85009b08c475b597193009dc8415b41637120097b54635db4ccf6009b5c9e9aedb9fc40093fba8ae8a3a4dd009749f6c99c5b3b6008d91e2a88f48cc1008d385f46abdb3f30081b68d9c2123a80⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113881,0x93a11958170c3a30093afe9a2de5cc230093b9cc6bdaa1b6e008f8bb9d154554c3008fd0f6ed7e93375008ff81b4c777181e008721fed7afdefa10089788c44b34d61f0089ec8f00ea7ba14009dd0800dd9ebf1d009908363bfaf956a009bfa717563165c1009713954005177140099d58167929033c0093c05862ef3830900975a603f914c9c80091085a4eadb9c3400932b49454d5630f008b1b11a51b43188008917a454e6648fa007f33d0f2fd7488c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114199,0x8fac4cda8a3abf8008fbb5d2afc6a64300000000000000000008ba52ad700bf066008bf28755dbc6294000000000000000000083332735a6a4afe0085a625ff2966b5f0099d61ea536fe1f100950aab18b4405050097ff4f346885d06009315cdeb57db2480095db8dbf8d99568008fc5bc1808d99a2009367989c2353442008d12ae626e69cf9008f57d4188a5437e00873895045db6f7f0083a5e7ff05b902c007532e05957c4bdc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113916,0x8bbc8fce7811faf00000000000000000000000000000000000087d5f5af68d1db20000000000000000000000000000000000007f3fd3e785f02c40095d413ed738a0950091097665ba3a37d0093fed415da50d40008f15e17689c0c130091de64a842faa35008bc8f5fa1abbcfd008f6de78ecca171f00891148f4c3c8471008b611595b91c0a40081f3dadb4c410790079f171b0910e8f0006d0ce85508c6398⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113884,0x91d3a54245ad1b7008d093d62efc368f008ffd9137bb58de5008b14d47bbdd2768008dd9479c02e6c780087bfd180e1441c8008b5ec65e5e0e3a00083e7ab81dd8df7b00872d6cb39c94ca4007b74ea6a8ea313d00710efe5e08c15c700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115302,0x836a74affcf068e00837f2933707a83e00838ae25e6dcf063007f02b16d509f283007f55c55ebd7da8e007f7eabfa2aa1a100071ccca4a2a34f4b007719bd14832767b007781b14fd8dd4ba008dca95aae4d4a03008902b871ebfeb2e008bea701caa6af6f00870778ce329fc2b0089b5165fee917a4008392df4dc63c9d8008728a7422fb0db3007f9882cd6892e300081820e5e523188c0077bf264aecb2f1b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117535,0x7f3fc558f1439a9007f511706bb619aa000000000000000000079b1c441594f180007b264e3bf44054900000000000000000006d5b16329bfa45300732285211d755830089a9bf428e379d60083dc686422b4c800087bdb8d3fe86efb0081d9992e7e9339d00858291fd920ebec007f5c8ff760a6748008301b5eb16a27ef007b55fcd188f62d0007d6f9ff832a0abf0073cd16308b12fda0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119215,0x7b1c8d2ef812d9b00000000000000000000000000000000000075a8ea1a45a645c0000000000000000000000000000000000006965e7ac398e34000857aaea6dd2565a007fa51dd7dc968cc008386bf687eb0121007d9c31b8646fa5300814d90909fb09cd007b291eb872c81bc007db9606f348953c007717ff3a6e8c13500794ddc8d427dd39006f5b4f5e64e0a080000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120442,0x81474809b5c23af007b6a510c4a52ebf007f4ddce1dab0a5700795e0679ed487b2007d182d7a2b4eae20075eb6dc0aead8070079676f4e04baaf900719871db508e41a0075009039247f4ae0065abddff5101c900000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 39413862668973922095977728405641500223460970047900518615306727

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

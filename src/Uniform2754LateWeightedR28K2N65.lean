import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,28⟩
def factors := Factors.ofNum 4268 5156 4429

private def p28 : Recipe := ⟨0,65537,0xcf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨39,65538,0xd7144cc333a4ff400d71504208a1e08500d7157c8e447db9000d75355c7ab16d7800d7590f443298bb100d75c5247d402dc700d72e819ab4ad1f400d75caf6571c736a00d775bfafec278bc00d94f8ffaa3a304d00d54544ae1eee50700d9ba33506fdd4ea00d5ac3ef9fd921c400db2102fb80ae7b800d715ce9a5ad1d5c00db745d889a40e2900d75e64269018e4b00dbcbed60e9f076d00d7851682b9b9c7d00dbb9b9355ec547300d1a891316a7c1a900d7110902a1b525600d711c05ff82e2e700d71238cdb28ddf300d74f0e31c4e55f900d754c7ae4c6743000d7580ab1edd164700d729004012d67db00d7572e0acff095100d7703e554a50ea400d5cd19d94be6c8800d54195ffd8e97ac00d72fe0cacf3ebe500d5a752e64137ceb00d78d36d476f1a8800d7128ad9c8e1fbe00d7ff63957811d5100d75a1c90a9e76cb00d939c8163b5f2ad00d77f952817e326400d91941a55f5fdeb00d171a9a9d86b38d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨62,65538,0xd7520f1154aa1aa00d753b97a621ab870000000000000000000d71f8cc28a8849c00d7274e415b6845b0000000000000000000d39c7fa97fe30d000d512895d862b28300db60ae90a7123d400d742afa563f5ee200db7918c00cff9c100d7567ec42b65b4700db825c9fa6dc43d00d754dcc19cf4fea00db6db06fd3eb53800d72c479b4182b6800db16a1eef198b5c00d5418a8426d85d600d712db8719b235400cf62f7ab874a0130000000000000000000d7483f9fbea7f6400d749e533e34dfb50000000000000000000d714811af15ea2400d71c2ca4683e0e90000000000000000000d36b719fdab640600d3f25296862e4cb00d7eaa7c7acc6ac300d73ae07bd94ee5400d906b5d9aa248af00d74db56dea8a36300d90d9fc128da86d00d74b05306b74d7b00d7ffb44890a64db00d721180f32a9cdd00d7855d246f3670a00d527a59b60db16f00d36ffa66bba121700cd6c92b39b4b59c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,69919,0xd5cb016ec158903000000000000000000000000000000000000d5306c92f6912d6000000000000000000000000000000000000d18a0c4e3f5dfdb00db69212818b3ea600d73b5e8760a7fc900db4b3bce6c8d80900d71cd4db87c067200db1af14ab75f38100d5cdffdd276636500d9af4d127d999ba00d53a85c7370612e00d7f9c38acac45a800d1fdf98de8a1a0300d39febbda92a6b300cb570bc7bcd59c2000000000000000000000000000000000000d5abb50433943ad000000000000000000000000000000000000d51155007d7cd55000000000000000000000000000000000000d12236a37ca2e9e00d7fb23e7b6353c800d72c85bb31bed6a00d7d28e79261185700d70d70d935a9b8b00d78fa229bb2654d00d5ae9eb44a7f52900d731b86c8a6c4fb00d51b1e65bed777d00d5667189839815c00d1908f57372ec2200d1184546d227d7f00c979f645322750b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,77273,0xd74a052cfecfe2300d568882a8452b9100d71372500d467e100d520b150bbcafd000d5a57207fb8c80e00d38effa97ced4e300d51bd06282d83c000d1b6feef50df3e000d31add654ba6a7500cdcf99b949cf81100cd336e5b03217c500c58fe94c52b9ff8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨380,82721,0xd127c6f0dba0a2400d12ed62bef5b85500d133791bedf2d4b00cde7a50a394ba4300cf12dc57b89938f00cf248bc3974d1bf00c75fe15533749bd00c9b85a9036cf06800cb23eeaa692bc7c00d79a305fac809b900d35012c014ad84100d7383c210c1e19a00d1f1d3a7e3ff2ba00d5a8feff0206b1000d136a1c2fbc4edb00d3e94375695971a00cf2fc4b40a3625c00d180bf72d6cb7e100cb4fd8e1ada3b8500cb008fd1db0a90300c1986b72f2b25ab00d125bb88eb8e21400d12ccac3ff4904500d1316db3fde053a00cde31644facf8a200cf1094f5195b2be00cf224460f80f0ee00c75283d55676e4300c9b1abd048502ab00cb20974a71ec59d00d52372caa812d0900d34e0d73e2b981500d3bddf67820778100d1eecaa4d23ae9b00d330a466ed9499300d134965b0bb26cb00d16121434be524e00cf2d7d516af818b00cf1899ecfd860ec00cb4c8181b6644a600c760cd16cc46fd200c1890ddadfaf0b2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,86441,0xcdad067fa634a1700cdb68eee8ce34d40000000000000000000cb5fc9773700ac000cb880a0c9ab137b0000000000000000000c52d9292e16b45200c72e2052532735700d5499b28aba2a6600d1097bec65a689800d3e02efe263665100cf77b7e6a2977f300d337e8a41c0f59300cdbd2bd957646d100d159d8bcbba152100cba2b82bec006e200cf0de048879bd7f00c7a8976e069a09400c72b2f837631b1200bdfdcd4818c43840000000000000000000cda64632bb6fce700cdafc28714621ed0000000000000000000cb57fa5b45a984d00cb800c2b78a33110000000000000000000c514b351ff089e800c720a939903d85b00d1d5d2af1889e7100d10617b25a48ef100d157f7e134dd0a600cf72a6f3856f5c300cfc066482d7812f00cdb65732d8c804800cdf406dabff6ec900cb9a9c9d08194e000cb88ce82aeaacd900c79a7f1654ea6c100c3a58d765cbf97900bdabe6386e36340⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,88574,0xcb2d1ec5afef565000000000000000000000000000000000000c7f5e84ecad475d000000000000000000000000000000000000c307de23ea5f45c00d1e426253b18cad00cd8251653ea00fb00d1585ff4c43284600cd0ab23fc99531100cfb38a3803b640400cb3264ad6c786fd00cdd418b4c3a211d00c91259fe9e887be00cb5a995ce9f60b200c3cf0bb0dccaf1200c37340912aef1e800bb12f4a57176ccc000000000000000000000000000000000000cb24aa8ba3b59e0000000000000000000000000000000000000c7e2232b34b99c5000000000000000000000000000000000000c1d2a409c21a00700cf59a0d0cceac1a00cd79f545715dc5900cdee3ced2bab7fc00cd046874aba58f100cd3999a26af5b4600cb29e06e9b7889100cb52fd5b0cf23fb00c90833c8fe1a59900c7f98cc7d3dd6e300c3acfe29103fbdc00c105c95770d992800b9b7c2a74576aea⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨430,90260,0xcbe0d7406f36ebe00cb01742189b702200cb5123b5e173ac100c95a414c0f1d28d00c99ff4fd9fe563d00c77c3a1e4188f5900c7adce3ed131e2900c53594628359c3500c524c5f5e60bdc500bf7a08a0af6bd7d00bd348fa09072ce300b57cbe477da553e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92284,0xc3aa52fdab0a1dc00c3b7c767369a6a800c3c09d983ad784500c10d93e842ade5600c1395aafdeada1100c1524c283d64fd480b9383322089ead000bb698187479745100bbde876b37e945200cba82c443b0a55e00c74cbbcfd1a6b8300cb1f13436ffca2300c5b1fe92cf165c900c9510883e685cec00c3c6a2cf7ff25d200c741f01c92282e800c1622025c91d43e00c37aa1a4104f47100bd1312f2d30acf700bb53c503cdb0f3a00b31c020b8affcb300c3b32e199884c5d00c3c0a283241512900c3c978b428522c800c1158b66a475ce100c141522e407589d00c15a43a69f2ce5f80b966ecfd14f0f4100bb79116f238fd1600bbee175313e1d1700cdb96a50e110b9700c7528ea822e6d2600cd2abea3e5c1ff200c5b9b0f174ba04a00cb5ebbc4831caf600c3cf7deb6d6d05500c94f06473b7920a00c16a17a42ae52c900c58a05c6239900300bd1adae6c10715a00bd6194bdfd456d000b33313458f6a4fe⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,93868,0xbfff2826b92ceb400c10712fe5848aab0000000000000000000bd5488e282e02e500bd87595de602d580000000000000000000b7099b12c2a073a00b7fab89fb4ee04800c9039eb256bda0300c394788146707d400c759d4a7deaa6b500c30390f34cbe56b00c590bf8406b519d00c10c4b2e8eadc3500c381c5ad7fb6e8100bda932cba98436d00bff11a9d965584b00b96173898155d7300b7daad535e1479100af7021dab92060a0000000000000000000c10b2e98b0c2c4800c112c7ba4b8cfb90000000000000000000bd6a808dc9d788000bd9df48b03eca9f0000000000000000000b7423f7e27eb93700b9199d4456f627800cb0e2c5dc69445900c3a364b5a8d52e900c967e374d18f88a00c30d9eacdcabe7500c7a109ccfc9ae6700c11811c668b7f0f00c591741e952fef700bdc035ba435aa5b00c302a7cd471cf7400b97f2bfe3d6d9f300b9edf8ef099f7e300afd138ac12be531⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94279,0xbd3ac349c5f2b94000000000000000000000000000000000000b9ca38c49429bfc000000000000000000000000000000000000b3caa10d8aafda900c536aad088e332900bfe31c3c386957e00c39cd36eabe5b2c00bf35b57a2ec9bb600c1df90824397cba00bd41c4604a5fb4500bfd314fc755c69400bb00039509765c500bd348628b0615a400b5865f1db3d2dcb00b52843ed633e0ed00ab9be641cf7f72a000000000000000000000000000000000000bd52bc6efccbefc000000000000000000000000000000000000b9f9e41fdc09060000000000000000000000000000000000000b521f424c28165500c7434bb212f3af100c10034d4b5aca5a00c5ad9b66e39281000bf49e0074daf88f00c3f30efa0f272f200bd59f6bc171960300c1e6118ed881b2f00bb18a300ae39e3100bf4110bcc7cccf400b5c845fe9dd3a5600b7344ef0418ecca00ad19cab16ad5fed⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨796,94267,0xc38299962c7f5fd00bd3b2fc70f9974c00c300da8a723762d00bb971e8b2c3b67200c129d7ff84ef9af00b9abc8189ee570200bf1eefbb6ea02bb00b753a2d805dcc9300bb6b7de8c186c0500b1ec7a31e51789700b356c23ca54511200a93085d2eed5e7e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨477,99251,0xb716bf3c8f7517800b71f4f52adfdfc500b724ef05ca4fcb800b3619b23adcec8e00b395c0376eb31bf00b3b37656ad4579580abfd5d64077c1c400adfed6a70badf2e00af4ed852f5614e600bf684123ffb456a00b9ec679d5d5176a00bdc6a6a567418d400b92bdb5418ff34e00bbf535be6ccd92400b728c3e15e7e12400b9cb22010906bed00b3c650e93017ae600b715d255b4da5de00af7f7449b5da0f300af2c52b7bab35b500a5c3b603032d3d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,100106,0xb3627a41d618e7100b36c30b0cec654d0000000000000000000afdc1810b45dfdf00b10d9d17dc6885c0000000000000000000a99056680dd863600ab67c17085cd6a500bbca2360c9ed5f500b73468211329be500bb1f256aff888f000b575aefe66d8ff700b93c8c00c89064b00b372f3648ed239200b72768b6efb6bae00b12299a8268c94e00b37fa56ddfb3ac800abf184c89e046cc00ab8dec046093d6600a31ac8b17e86850⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100213,0xafcf40d7b1ea2de000000000000000000000000000000000000ad4d33d1edcae8e000000000000000000000000000000000000a7556f644d058f700b9241b51b1a93a200b3861117ba324d500b76e5643af1fac500b1d979ac9c2bd1100b595808e4faf85400afd8b241bec2c7700b37cd6615ac733900ad6ff9d389eaaf500afee860a47e178100a9179d09c908b3900a7f08497bcf0b33009f3f9d771651f7c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100532,0xb57994f3872028800aff304d6c3e14b700b3d780bf104a04500af2d53ca1735a5900b302c6e9e41f99500ad2917c7fc2ddf100afdb819f8529afd00a9b8d082a6038ce00ad22f0726c1fd4100a51ad2abff3000200a51d3e5743bda0e009b4512fce33a028⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨315,101771,0xa9542d72a19a27300a95eb0c3160a22c00a96598571d818ea00a59c7e66000454900a5dad3e10c4616300a5fe583bdeb3e74809f0fdd5d15da0a400a118c45222b383f00a1705114a2dec3a00b1e8641063431f300ad3da2bc3198cbe00b12c599bcd8d0d000ab78e2ce3f8715800af421a19e541dc100a96a4c945ac25d300ad1d5f02913d70e00a70a70f545059d100a947e07dcc94c7a00a1a5e5e049736fe00a1522465110482a0097e295194df18b1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨290,102770,0xa5aab89297b62ab00a5b6991f98afcf60000000000000000000a312a84e5739dde00a337fba99cf8dd100000000000000000009bc5b11666b48f8009d9123fc43c660800af32de5f243a18500a98a8a57114712900ad7666fd8f32adb00a7d0e3c3f61073c00ab90996fc5202ea00a5beddb3e6b306800a9693546c47dedc00a350cf8f05003a100a5c1be4ae346fc6009f146c8e1723f53009dd0a27ad42c2f200953b328a7e2b883⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102926,0xa313fad69c0e05f0000000000000000000000000000000000009f7fc7f607d312c0000000000000000000000000000000000009986b9488a9b90000ab82602936c756800a5ecfae914f73b900a9d78832043beb400a522f4c2ae5a44100a7faf50d036651000a319b34afafc0c900a5cda6a0a68cb43009fa88d3c046d49100a3227b9ff0b1388009b3b11c6d0f39a3009b24432817a7a5b00916b8655c07b59e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103133,0xa7ed8773a23da3100a337efd9fda2c6a00a72c57c44ff74bb00a16f1225a8427cd00a54121e7f5c2790009f60579ad8d7be200a31f85a73ab8088009bfdadb588d39b7009f584ae0f833c90009745a02197b084b0097542eb51f427eb008d5bf2b824e63cc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103849,0x9b97665f609a34a009ba35615dd2079b009bab4d5085363bc0097f0693611f91ea00991af66b393466f00992e9c895a8b4e600914009023a0d2eb00935ba141c9a8e630093b9a0802185f7700a537c00d18401b7009f88fd70be0645700a377e210f1c0bd2009dc914588d3dac500a18bcdb25d8c930009bb093c184a33bd009f593133aa2ffe200993af5b8901297e009b8b01d803680d90093f53e808b44b03009379b1e0b170f2e008b042ec0bde1b13⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104125,0x990144637fc9b4c0099082229f5601ce0000000000000000000954ee8f751b5732009579861c195a9ef00000000000000000008f11d75af13df00008ff7983c27d5ee600a17fad7b2bb33d9009be31fba9e8563c009fce634bf05f3d3009b194625232a6ea009dea1e53fcced2b00990cd6f89807baf009bb7339f208eb9b0095956abd7655769009912374207bf297009151e515db8593e0091087e2929d663f00875cf70b7cbba46⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103573,0x95423feb655566d00000000000000000000000000000000000091bd90aecc1496b0000000000000000000000000000000000008b846898f5f9dce009dce446fddb0a2200992337968d16da6009d17f88295f71bf00975547bbea85b6d009b2b2f2c535158b009548d1f5da72f0a00990ee860a0026fa0091ecb2a12060850009551c0c7d8748f1008d6081e075cfdc8008bcebd9f8c9a9d2007f65719834f5fcb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103483,0x9b0ef09b7cb35620095551a1b8dd1b3a009947b1e2a5c92be00938e98ff576570b00975b178e8241eb1009179776a2dcee4f0095313ea0a165ee8008f0726074e3e9ff009157eb1128f39230087e59f4b554c1040083fade914765a640077ec97a4dfd3f93⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104789,0x8d6d158f19bf05e008d7e895db43ece4008d886b0d892380a0089648ec3c5ec1cc0089be374a2ad37ea0089ea5b3f8415807007f3d3761749ba5d0083732f9274d97790083fa8ed61503404009736aa2d24214db0091850c7ce8c5a55009570b7e3f2e50f8008fbbe07aba251c9009377cd4235e1125008d8f26baec671ad009132debef94f54b008b031f023b9ece8008d22c0f25ce44850085254b6731878a1007bcb42604c76fcc00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106772,0x897b7a35a3ce0a000898ba163c8cbd1700000000000000000008574e3d9e80d1950085ceea2ac68c31e000000000000000000079dde1af16bed76007f7ec156c21916e0093505b4926d5fd0008da1ea709ec968800918728fe2ce8ae8008bd23bb3c290eda008f8535712bdf7d40089965c25ca600f3008d39cda8f4512cb0087033afd75b1ffc00893d4eceac6647100812eca092bd48740000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108072,0x858ba9ebeb52a0100000000000000000000000000000000000081a2f5467625ad000000000000000000000000000000000000075ecc6cc36b6722008f5db0a1a70be3e0089b0428d4f12659008d91d331be3324f0087dc4b91a3a1fa2008b8ae3e222b70c3008598d4aecd54d6d00893b80e261f479d0081f7de32a486fac00853e944a6eb68eb007bc9933920fd8970000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109118,0x8b620747fbf6a2f0085b3d3d3508d9b2008992104716dc4220083d99aa5b95e25c00878327ce188803a00818a273ee02d94f008527c742291cec0007daed5a504f7dbf008104caf68c7fcc20073268d30f7bd6ad0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1734600008213386039096598806891576508834208731191439003212909469

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

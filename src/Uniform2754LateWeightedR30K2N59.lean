import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,30⟩
def factors := Factors.ofNum 4282 5249 4457

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨57,65538,0xd5d0021c798cc86000000000000000000000000000000000000d72e2d2214ca656000000000000000000000000000000000000d76007212904ec000d90de125e138a3a00d50644525e4ac1f00d968383816d6dd400d55e331f282e0cd00d9e04140cb587f000d5d083d256c2eb800db3f3b04ca691be00d72fcff9aa6839800dba03d252db358f00d76c2722551e7c300dbba0cfd6e22bbd00d1c6d3062917644000000000000000000000000000000000000d725054a8709d1f000000000000000000000000000000000000d77d69cec9261b7000000000000000000000000000000000000d7bb3863564193d00d57952b2125d75700d54b702f8b039a500d5f795cc95e0dba00d5ba74f8705756900d74f8d60ba80c8f00d7255867166f6a300d7bd7d5ab60c04d00d77f828d2e51ad000d9208001fa84b6900d7cac226d6d516200d91e8309d9e931500d1f11ed17974444⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨159,65538,0xd7a0c37e0bd64f000d758116e8982bd000d7c53b76b4fa47400d773302458ae76800d7d9ad3c2bd0e5700d778c422e30164600d7cb1549dff613900d753b9e47e4b8ed00d7658c5eca4ecb500d57086dd25060ec00d354717dbb922cd00cf5afe10475b33e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69094,0xd5e94a3bac18ecc00d5eff4c376f7ca000d5f455905cc874300d5263ff4409b7db00d53e44fee9766bd00d54bf4a2c2dbb4800cf50466e4e0bd2500d17a537d5596d5800d1ec67fdbbb501900db8536550e38aec00d7547c95ba372cd00db672e2c4ecf7fb00d73562cdabc33b100db33f7aae9ee07300d5f751285fa2e2300d9d3db4299fcd4100d554a3eb8cd585300d90c3ed64dbe05100d3191cb1cfe0b7b00d34ee0406e4601100c95a0c6a69e498d00d5e66c5add6384f00d5ed16e2a84262300d5f177af8e130c600d524168434a2ad200d53c1b8edd7d9b400d549cb32b6e2e3e00cf46582f94de5f500d1755c5df9001c100d1e770de5f1e48100d91612ccede46f900d752add42833a3b00d90163f5d840f4300d733b73f318c9c900d7baa10d19f0ad600d5f4734790ed7a600d7518c87deb050500d5527a7b80dcb4a00d5839c7ae92162e00d316a12221955af00cfbf399a53775eb00c94585a2df5d66c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨604,76369,0xd3ded5e402fdc9e00d3e5c3b20b5836f0000000000000000000d1f40e85553cd2e00d30dd5bc67b02ec0000000000000000000cbe404dd307ba1e00cdeb53c07b7855000d9f7ed0416cd04700d5a97c543b469d700d9a27484bb3d98800d55a09eb6d903ae00d93db3783bd7e6500d3ea8a777e3c23700d7a4db43868bd9200d31ad7f469bd3b500d593db7b90f6b7200cf59adf117bc77500cdd086aeaf6a12e00c59780c9b7279180000000000000000000d3d867d1b8ead5200d3df4d237b89cd90000000000000000000d1eb100cb91ea2b00d3094050d24c4d30000000000000000000cbbfcf806121c9800cdd7b18b1449e9200d76a7d894b0c0ae00d5a4aee92926fd900d72e2cda2646e0600d555f0191c06a6300d5cc31fda053fe800d3e40e20fa0afc000d5322a9d49cd64600d3163474f68196100d326b23de81255a00cf4f650749e7c6e00cb47197d0c4733a00c54c1bd0180adf1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,81612,0xd189af9396a4886000000000000000000000000000000000000cf764714a836830000000000000000000000000000000000000c99205d4627b7a500d7f3668ebee4e3800d39b6ec1379dd2700d782b167ae3b2f300d336a8896ff650000d70dac987100eb900d18ed585e13f4f900d54171a459c5eec00cf9137ae9ed754c00d307d3191e28e1600cb6c78b50c98d2d00cb15e427d9b311e00c18fd4a7508a873000000000000000000000000000000000000d17ff62de4e9a3e000000000000000000000000000000000000cf697c21e24f1f3000000000000000000000000000000000000c9655ae237fc90d00d568dfc96e28e5200d3938217cf6d8bc00d518b2fd82ef1ef00d330269d5c0c26200d388d8f74d0623000d1850d7938b1ae000d1d6e08e02068f100cf84223d39422c500cf849b43a1a864700cb539184e8f6fb400c78b3ced50636b900c1438939d2f4aa4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨445,85852,0xd32c946b1fa625100d144c521fd8711600d1bb4a92ec3a98800cfccc31ffcbd3cd00d12163b8ba5da2f00cf0db7c867eb00300cf3c1a3129cfee900cbd4383f50d625100cbc0b27c014980f00c71a33bd80bcd8700c3b6e8ec75c7a6600bd060333ab39317⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨307,89707,0xcb38ebc648c14b600cb42771a77afd1a00cb48bbcfd7ccc7900c7900cdbb14ba3100c7d242685af7e9700c7f7fc07995bd9274bfb0f00dd64c7ab00c305f6884f2734000c35d5218047dcfc00d320febe4961c5f00cdcaa58a1b37f9200d19259dfd7f823a00cd33fd3a28409bd00cfe6b2c1967e22000cb4d0116cb3d55300cddc72a5eeef77c00c907f634859a5fa00cb187f8bbaeab7f00c392c8c78cf005100c1d07173e20708b00b9781d7f120410f00cb39b08f63d6d5600cb433be392c55b700cb498098f2e251700c7917810cae855600c7d3ad9d74949bc00c7f9673cb2f88b774bfb95479428774f00c307559f0b4610100c35eb12ec09cabc00d1764a6ed10eed900cdcb9899b96675d00d106292469dbcd200cd34a2f7e7d351400cf3eca4ada392ec00cb4dc5dfe652df000cd3b5a8a5a4c09d00c908abcf1268b8c00c97c767da78c60000c39427de490ee1300c13763d9312c4dc00b97bf2f91897a20⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨420,92590,0xc77738483100b2300c78218def69397b0000000000000000000c3eff602fc7a15800c51e198fbaec76f0000000000000000000bd69d4b23e71f6000bf6502e37da729d00cf72307d633e8c500cb21fe7307cf98d00cdf36e6dd81902600c978f0807c4c21e00cd24b128583a2c900c789aae97d9af9800cb1b369a8d9e21200c537809451ab3c300c7697efaab485dd00bff8f50fc6be36300bf3f2fa5e26e96800b5ed629ca6fb2460000000000000000000c778d916c2b3e4600c783be3a7fca16e0000000000000000000c3f2393fd23861400c51f49bd513c0ce0000000000000000000bd68c98596b703700bf662a07fdcb8dc00cde085ba7ad185900cb233503788242200cd462e962ccbcc200c97a83759fd8f7d00cb8011a165fe66900c78b535eb5f359d00c976a7fb56f008d00c538b9ff08ce98300c5e4bb16aefce1900bffa5e63396481b00bdaef93cb67656100b5da1965d17e9b8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨458,93849,0xc3c8b192a5a8523000000000000000000000000000000000000c14770fc37af593000000000000000000000000000000000000bb32b8ab1b02c8200cbc1248ac36002f00c75de20c03cc9b000cb2b73c4bd7f4ba00c5c1e34ac5bee4c00c95c39f37ece62300c3d2ed160e03ea500c751ad40e994c6300c16f6cb7495269100c3b712454b0d8fb00bd0dc1547c6f90f00bb84ada528a623f00b31910295a495b4000000000000000000000000000000000000c3d3fda14ab680b000000000000000000000000000000000000c151292f2c944fb000000000000000000000000000000000000bb442eef42805b500cf002ddbb597cf300c765d8030e764c600cd559968064b1e300c5cc25cf2d940a200cb8d3cfb8c3f5e500c3de41848f1623600c981342b7474fed00c1793e1a07719c400c5f4de8f9bc5d0700bd1761bc1f8977c00bdbb6235cf86c6400b314d93e7aedb34⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨981,94324,0xcb31162d889cfbb00c3b1b3b8a2acab300c994ab2fdea683900c315bb075efeddd00c7d304457ef640200c11e9f0fc0d16cf00c5bd5c1aaaf829200bdb57b8465ad39d00c313cb2c90a139f00b918635d842101500b9e9ab58a42634f00af3ffb5233cd18e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨588,100204,0xbd6686baf09817b00bd721d34bd7720800bd79b980a15255100b9ae0b1437b2fc000b9f1a6e8226ec4300bb0c1655e1038c974b31a2de51a4b9dd00b5206aaee608abb00b57b277fc40eddc00c5e45526b24d36900c14acc4377170f000c52df6ab3ee0a6700bf8d27d919f0bb300c3466e2b2ca8b9900bd7ee8dd20c562800c121a620c50f89800bb184f4be1fffd500bd48cbf009fec2400b5b2afba4cb31c700b541ea695ec37a800abd6d2d54351a8a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨313,101336,0xb9b33cb0960a36b00b9bff2d5ff5bef60000000000000000000b7152b3b663a33500b73cf511fbfeed90000000000000000000afb214d7047281b00b18c8a99691b4a300c3283e6c824d58700bd8d1a49b474f5200c16dfa54fedaea300bbd926735e2a06700bf8ad26e1bf140c00b9c8cd8b6794db200bd653a4414b247d00b75771caa5f6c1e00b9b9a41ce5ce81500b314a4d09f8c08a00b1a2edc0790814b00a919ae1a831057a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨370,101491,0xb710ea760167332000000000000000000000000000000000000b3784ee23d753d0000000000000000000000000000000000000ad6716d1bdafe1400bf690000157d18000b9dff519b621eae00bdbe2d723cf3b8700b91e8bffae07b1d00bbe3f3b29f1559e00b716de83920bc2200b9ba8cbea5bbd7700b3a2f984ad72a4800b7147ea5b3b238e00af2d43cd7509e3c00adef5789a7e07ea00a53422dd40bd29e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨451,101698,0xbbbea412ac649da00b726072bdb1de5200bb133f4733674ca00b55df3e0350704800b928cb00d29dc1f00b3516189aac60e200b70a5ec84c03c4900afe3ef53a7e0c8900b33a93fff85206800ab22a62c01e9bbe00ab12860f021229500a12982daccaf930⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102817,0xaf7376620e34b2700af7f66a916135f800af873defa53392400abb208b4a8481f100abf67724c27e4b800ad0eba748b8754174a505bb100f30de700a716c7f510c89f600a770c0ea287ffdf00b91573926bd5a6600b367b9f80230d5000b75142e0a4a4f9100b1a53765dbb93d900b563c1fdbe6a8d500af8c957ac3e75d300b3340dbccddb8b000ad1b197dadaaff300af54021053a9da300a7a7d146bb8ac2600a73c82aa4faa7ac009dac19b16202ea0⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,103736,0xabc1ff4e3dcc21500abcf244ab5682770000000000000000000a916ed30cca20f500a93f263a3585d090000000000000000000a1acdd4366fb9f000a381da565bd400600b54fc7fce70694500afae8a556402fb700b3953ee9361923900adf51d984410b6500b1aaf10d56f6b1d00abd84c04dc39dda00af78cf9ceacec9600a959ed5ee0001cc00abc4d38eb61c6d200a50df5b155c5dc600a3a6e4737690806009b110feecbf716d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨345,103839,0xa91981c32d30580000000000000000000000000000000000000a57a5d6ad19bd790000000000000000000000000000000000009f652b12a6edb1200b197abcb1bc772d00ad037f7d327a8c000afec6b0f6e01dd400ab2ec2fa0a0fec400af04d76ebd203fd00a91fa998af91a4700abd18f5bf39e62000a5a56ec70917da600a91b8078c8cdde600a1278015016bb1d009ffb21ccaed8fca00972f2a0c5648d09⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨421,104006,0xadf6b556ee3151700a93d22fc0e20a7b00ad2eeaa87c961c900a771063785d830900ab3f479c3ce399000a55bb0838702fe000a918135763f58b300a1e77caa286bc4100a543baecc34bd37009d22a29e4860060009d1b818181b81de00932bc3747398b2f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,105058,0xa17fd634ef5f8e400a18c23de00c95a300a19438795d19a75009db9ac118a3e1cf009dfe9b17aa8361f009f12f1101e5c2c174970b05dea4111e1009919ae9dfb9bbb8009973a67976b812500ab37944d1b1c68a00a5838e1904fdbcf00a972bd2ca32070b00a3bc3a5319b785100a77ef2e213533b600a199b9cd55a322100a5452ead73e51a6009f1f67584557bb400a1620edfbf625b50099aab629b07c89500994c9421b8bf865008fb284d08a5aaed⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105858,0x9dd3b46ead0d69f009de1464c7c3e50d00000000000000000009b1e45492789e99009b46f7978bc631c000000000000000000093bbf2f096aa08f0095896fdd0bc67c200a77940ed3f9b4af00a1d08d65f1dae6600a5be572f6936f5d00a109182c0c5413b00a3cd6718214b16c009deab9c4ebe066a00a1904a79abf403a009b620e0b718de7a009ddae1a975fb52e00971205d58f352870095c1706532c120b008d18c4ebf0a7653⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,105833,0x9b26953ab094ad400000000000000000000000000000000000097872a6de36ebf90000000000000000000000000000000000009173a454aa1906700a3cb61273e44a3a009f1921bb1e9fd4400a31053d3fb11a5d009d420ed7a17f40700a11b7e63770473c009b2cf6660e177f5009df202bc99d88a00097b2f2805937eae009b2b93898c730df00932f78bb0748aad00930fc946c5c8d1f00893b16071aa4cc1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105908,0xa11c8bb5e6522da009b597b0b1220c62009f50e70804a1f9700998b15c2520869d009d5d4338ce4cf7000976e8222cc6ee8f009b2de057a13f3370093fbd0e8e1c9f6f00975957f1efb9c86008f2fb2658a6c881008f324bc762ff21c0085239220fb4cc0f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106581,0x939c0c4a2a85a980093a876dc00413660093b0c013b4d5a18008fdff5b7c7c7aea0091129c2842560be0091262fe4c32140100891b45f65f76d44008b3c9d536e56e28008b9448131893f19009d5db1d68eb2a150097a77f719b9132b009b9a5d33adbdca00095dee2e5c136ebf0099a31bbe68a5ea70093b63cd04f45050009760d579116aeca0091327d86b6a4f3000938102e4f1d90b1008bcbe248e8f84a1008b4a28f923295f50081ae006448ab74c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106829,0x8ffb8046093b748009104c3012b5430200000000000000000008d3bbbd38111f9e008d65a23853dd1f6000000000000000000085d9bcf64a7e92f0087c0fa92b2550b10099a3254c7cdb9280093fb1bf3c43e3950097ebcf85a399e7500931f295fe2cd13c0095f9e523140b8e400910992039bd963c0093b61418355fcf4008d8112f5dad6d17009105c4c7ce748e300893019aa7d168da0087c64b322e61282007f1b3c688f2fc9c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106236,0x8d373db05bbefd9000000000000000000000000000000000000899ca906f314f20000000000000000000000000000000000000834abae055cada40095ed5daa92aff8c00912aaa5f5498b220095230979b9768bc008f54978ec9195b100932e0704c518e39008d3dd14fbaf4b210091089b690fe7d7d0089ca5a656247142008d3ca59d3be38460085361156f1a183c0083828fc76989f4900770636f64460ce7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106096,0x931ba3ba7d244ac008d573210d41f29f00914e4f94a23e15a008b867c98a98b2ab008f582488b89b58a00896679f210bace0008d250f2756562f40085e0d7a24a4a3b300893ceeaa515e2fd007f9a6f6b4e711dd007b83029699492a0006f530941aeb3009⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107386,0x855477501bd01ed0085650a58e513baa00856e6cc45ce169c00813e8ffed9f687e0081907a2d2acd2d40081b8ce308eecfa7007709a07d4b97ce6007b3918f93a21c0e007bab82b2826c479008f3f827089adda20089809f7fd1b0fc5008d71be395bf7a0c0087ab7cbb901d76d008b6e68886bcd51b008574d1ba26d7863008921a8ba88bfeb10081d248676541b94008505fa2a5a01580007bef26981b2809f00734802f3cd8096200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109379,0x815c7de7eebd59300816bab47d30261c00000000000000000007d47ad213db95ad007d9952de257f0b30000000000000000000719029b4006eda1007742db3e03e2385008b545acc3b59b240085968d28a628cd800898211c430f835b0083ba00bf56d7ea3008775a8a798694be008175bf642d1dfdc008523e305145157b007dcbb12e9b7bfb600811b30f812a03150077ff143b6ad84890000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110680,0x7d6694ed40aa45f000000000000000000000000000000000000796cf352837db950000000000000000000000000000000000006d9ca2af12482a900875c7ef477dffd200819e3005bba930c008586bac25093056007fbcee95abafa28008375bc1adabb636007d72cf5bed9d232008121c4b47fdff660079b96751f3bd37d007d1a8bc53a53b7b007381f7a9a301c580000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111695,0x835bee942fbbedc007d9be7b3562ba15008181ce7628deb03007bb4bcac9e3bb3b007f6a059a63d40c300796177e18e5e57d007d0d0058a22c77d007575ca0f77e63070077ccd12a493487d0069ed4bd6e73da0f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 78758612069742297138047818127550084537272834300421429127354484

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

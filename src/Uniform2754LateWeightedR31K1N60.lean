import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,31⟩
def factors := Factors.ofNum 4280 5233 4452

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨55,65538,0xd5cfde9a3968d6000d5d09cfdadd4efa0000000000000000000d72c05caf47638700d72e99d6f96cf190000000000000000000d74cde756f13d9600d760ae4aebda1c600d90e390b662bb0100d50699793d4339800d968adf112d3b2300d55ea547bea58cc00d9e0e0dcb0859a200d5d11eb38b0b12c00db3faadab0bfd5f00d7303cae8f0ac5b00dba0e865b8e889600d76cce4c17f3ac800dbbb4b797a522a200d1d09d8d09d7f980000000000000000000d723f6653cc9dfb00d7247003b4c08d60000000000000000000d77965b6bb2bb1b00d77cb0fb56432790000000000000000000d7a1419bf68146100d7ba9152a63a52200d578a6c857dbd2700d54ac456a279cd700d5f6b0e8686c51400d5b990372da9aac00d74ef6c2667c5c100d724c2df69378a800d7bcbd971333f2000d77ec816e3d91b600d92016383ca065800d7ca0ef625a1bad00d91e816735cd56000d1faaa569fa454e⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨71,65538,0xd73065e141491f0000000000000000000000000000000000000d70ffd8044a28b4000000000000000000000000000000000000d5076cc5d4a3c5900db2ea8992a1cf6b00d716335e66c4cf200db48e445106e3ea00d72c59f765bf10b00db577f9681368fa00d7315932323b71f00db4c9c873177f7d00d71444cfee0370200db04bee8c135b8b00d531f9d55b69aa100d712bf02de90d7f00cf3baaeb6927e50000000000000000000000000000000000000d77f22362932bb0000000000000000000000000000000000000d755eb631c4a8a9000000000000000000000000000000000000d547c499b2c429f00d7aaf1438f1d2b100d75e6e49f80a85d00d7d093ba1c46d9a00d77a3f0c1540cc100d7e5f79fbe1108400d7805911c20752300d7d7b3035a9dccb00d75b62be529fe4f00d77123ff8613ac500d57e217158e35d100d371f3f30767a6100cf7fac12fb0a1a6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨185,69015,0xd7c0ef8016aab6400d75dd6f9ae4a2df00d7a0d6fa93e2ad900d73f01ebd6fbe8f00d7688dad4e5af1800d7053d117bb16a000d716589a172f77000d5661c46911f0b600d5472127bddb02200d31bd67fd369fe300cfcdc74b4c18dce00cb367cd3e024ebb⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨336,76182,0xd3ee9949aa22b1300d3f7d7cdb64d88000d3fdea103ee060100d1f1f6ea10f754600d3124d413496bfb00d320ba7e98fc05c00cba1103d77653df00cf0a26faaeadf5e00cf62042ba0fe3e800db06db2ddbd284000d5bc3d12c8e423a00d9b562ccf5fb02900d569f4393501a8c00d94c7b74865673200d501067c335b43400d7b84090bf5026c00d329e217922370300d5a8bac0844620100cf97ca30cdc7b7400cf581f1898e15f900c5cf6120c1a30c600d3eb93082ca5cc200d3f4d18c38d0a3000d3fae3cec1637b300d1ee046cca9ad3a00d310540291687f300d31ec13ff5cdc5700cb921d8fdcfca7800cf066a4f4813d0300cf5e47803a6418e00d778f3949a0bc0800d5b9d4a28f158a500d73ad702588a57200d567f5df582dd1b00d5e022fab104ed200d3ff06b6e939a1900d53f6a1ff3e050200d327e8d8eef52fc00d33577111f2724d00cf940d85672d91a00cbd53c833f38cdc00c5b86159159eea6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨478,81279,0xd1a0248bc6b457400d1a79ff40ea8a1d0000000000000000000cf8490fa4e1256900cfa96ad8bfeb1b00000000000000000000c94ded4cabe49c400cb5f36f9855f26500d906cde990e7c5400d3b1940a14e925700d798fe43386542000d3495c30ce2344d00d7200cb276f779900d1acccb957f2bd600d55f0829884746300cfc1baca507305300d331d6e2de6948300cbf4859263953cb00cb47fa3c6bd228600c31c327b75c11ff0000000000000000000d19a587f1e6b4f600d1a1caf39c287ad0000000000000000000cf7d25a2f1635fb00cfa1d6ffed277350000000000000000000c93338bf97d567c00cb50b607570233200d57a90ed7f48eca00d3ac94b2e81228900d527db30d3bf9fd00d3455d31371918b00d3a200d4356d82e00d1a6f19f83e205a00d1ffe087dd65d3e00cfba0d3d6715e8b00cfbfff4ff5bc94f00cbe55048f79b12900c7d0a2bc9d0b7f800c1db5cc7c2afb40⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨476,84843,0xcf3c277019534e3000000000000000000000000000000000000cd1a2c449a7ba52000000000000000000000000000000000000c71e9239087290a00d5c0167380854b100d16ba9efb0c184200d54d52eb758eb3f00d10746b142b1c4900d3bc198ebd0e92a00cf40eb150617b3400d1f81c228545dd000cd31490b315d76000cf889f86a360ea700c906f74203fbbca00c791126ceeb68a000bf21a81364c09bc000000000000000000000000000000000000cf342d52262905e000000000000000000000000000000000000cd1043ba93c8492000000000000000000000000000000000000c5fcc283e156d0f00d343af5bdc3ba2600d1648a0f97a62c600d1e3e1bf812fd1900d101a9ece37fd7000d1436fc412564a700cf38e37f1bab30900cf713b709b6eff700cd2721a6b28fea700cd21670e477868500c7e9ecb4839617700c51de58c80f4c9700bdd5262af4533b3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨446,87893,0xcfedbd24410622100cf088de52e262f200cf63757aa4389d600cd6df11cc1a3dfa00cdc3834832d44d000cb9f351c4e3619700cbdf1ede163921b00c95bee166783cbf00c94a41a08c1e79d00c39714c517ca3d000c1431ee5ce21b2e00b97d2084cb955a7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨305,90987,0xc7d5c9baee71de600c7e47b063cd259c00c7ee2155b4dc21e00c526d853f5ff37c00c5580b64519845500c57413e32fbfd6776bd3fe94547c22a100bf7d44b370c2ce900bffb4880764895a00cfc43dcc94c37e000cb64ce3253b76a800cf36450f368621600c9d7e21f817c0f600cd7117b0aef465200c7f4b4573aab38a00cb631955a680a7700c585ddd58e55ae400c79ae16ac81365800c12433e25b95ef500bf567efb0c6957200b7158286fb43b3f00c7d6f2aae942ef900c7e5a3f637a36b000c7ef4a45afad33100c527e52b01ad0a000c559183b5d4617900c57520ba3b6da8a76bd45f6f908fba9e00bf7f409eb03fb1b00bffd446bb5c578b00cf24a6857276d1200cb658bc96a0a93200cd94140d33d4a8700c9d8e09f90e39dd00cbe3383be5a3cc600c7f5dd47357c49c00c9d5d18b8475b5300c586eaac9a0380700c716930408157f400c12531d7fb5460e00bdcb27c7e94125000b7184c12fd5646e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨369,93376,0xc5168ac1afec1f300c51ec6c53c2e8f70000000000000000000c16c16ad3b62d6f00c1a48bd32ee351a0000000000000000000bb17c043397648600bd058b3d74e031c00cd199aa0e7b8cdf00c7b7aa376b74a6f00cb78aa6d5ac653800c71b28c8dea9dee00c9b5311fa2cb54700c52482712a957b200c7a2ddef462478900c1ca2cdda1d650300c508ae96bf6d17f00bd7091e93030c5200bbed7dbf7a777c200b37f15523217cf50000000000000000000c51d5391af35fca00c52593042a0d17f0000000000000000000c177f0610964abe00c1b07b14907ece70000000000000000000bb292d97530c22c00bd11efbd7a9918100cf40b05f0ce22c400c7c0fc1c6d40e7400cdacf1d4d847aa400c7213a1adc522d100cbf1df190edb9cf00c52b5106e7edfe800c9dd00cce3d8b8700c1d629cc450a76200c72d6b121baeb4200bd7d2648dc9058600bf18fe0dbaf770e00b37c82242b4d8bc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨818,94317,0xc15130cbfc52eb1000000000000000000000000000000000000bde0e6ed9559353000000000000000000000000000000000000b7d4dc4c310f36500c95041b9c01776700c50566d5eff676700c7be1e67537db9a00c34e5676a69ed3500c701efc4f19701700c158d99ea6551db00c3f19d73e16697f00bf0dfaa351b908500c1426e18e3078de00b98e12dbc98d96300b928152a4f8770c00af87dcb5b1dc598000000000000000000000000000000000000c1623a70094b6f1000000000000000000000000000000000000bf00c9b9cb598fe000000000000000000000000000000000000b90e894b8d7efc400cb7eed591008b8200c5106fd4c55602500c9fc098f9acc44a00c35d1a7b0455da600c925bc943f3efed00c169fffcd69165e00c71b572b2f63ae900bf1ea5cdcdc450c00c36f2e70c74a32300b9b7f9280da92e700bb512d5a56e135100affdf98fba85b47⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨912,94586,0xc7c41d335e383e600c1494a95be1113500c72b0a579c1a3f900bfa5dd9c70f5ff800c558309dd85c57a00bdb4b84d6f4244a00c347a6d3140247f00bb5150944f698ed00bf96949aee3210a00b5cd13de9ee1eb400b762c71cb83cbbb00ad0b0dccad70434⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨527,100077,0xbb157e18b8cc4b100bb1e4eea40d584e00bb241920fe4de7b00b754c7a8e1f99c900b788dc27c8bcbdc00b7a688d45ea829776afd180dc07fdf6400b1d778a41723fd500b3364e6fcc0cc5000c3731a59defd12f00bdf9cdaa0ed1c0300c1cfc9b59921a9800bd30983821c9e9800bff80f5611f141500bb280af3841e71d00bdc46f02c6f5b2e00b7b95d68162d5ff00bb085aac49a322900b363f1bf28891d600b30c352f5109cca00a984cc23a72da29⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨315,100975,0xb756f8fdcb06f7100b760c0b16e0e7fb0000000000000000000b3be9c355dbaf2900b3fcac07c8d170a0000000000000000000ad640b5b8cc880400af44c46a57e504300bfcaced51f28fe700bb339201be273c300bf1cb82c7132a7200b970888a6e0c67c00bd358f4a807fa6000b767903e7a323dc00bb1b92023763e1800b512fb3ea92d76900b765e0c47aa921400afc5578c27abfab00af595d0ef2edcfd00a5d7771f6c965ce⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨369,101044,0xb3b4b985fe36fe3000000000000000000000000000000000000b131e0332fed285000000000000000000000000000000000000ab28179fc2a325700bd1c0f604bf7f6a00b779daf45d3721800bb60ea59a87afe400b5c5e411a9ec8fb00b981b30da372a8900b3be0365268889600b76443f730c138200b15383bf663e03200b3c325d973b6f2e00abef3857e3ba5bf00ab9d9f2e459f71800a3028ccf809d77f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨452,101299,0xb964f7064e2020f00b3d6243230fbb9300b7b9ea0a4fd6feb00b3192b951ac9a7c00b5df5afc9ad9dbb00b111182c45cbe1300b3b15ece563d8d500ad8baac8209c19500b10230003c35b9200a7e125f63b84ec900a7cc8c38c7a7281009df6af1a4147577⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102516,0xad2fb14a235a51400ad395b34af658c800ad3fb400d1cb56600a96591bf71a23f900a99d84e4d25805f00a9bd6606eae8af476a1b6bda805610d200a3d006d57f2596300a5327c1a609300900b5c14f7f0a0ad5700b1233eddf2cd80a00b511fb21e86156600af5648fc5f710b000b3224a4c26be3c300ad4406f77f6669b00aff97ded2786a4300a9d1a0ca1c81c7100ad192076fed688a00a5600fd97d345e900a50ae7feff8dcd9009b6bdbc4e67ab5e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,103524,0xa972946dafc9d5f00a97d4a0dc9d0a4b0000000000000000000a5ce8b41358a5de00a708443f50d3d5200000000000000000009f6833ba4ff5c6200a142e2b7775389600b312acce13c789c00ad600928ba69af600b14c43f43c607a500ab9acf8de060a8a00af5f2d57378931f00a984bf56222b53100ad3735ce2f75cc600a71e3aa1864bfd800a97857597e7d78300a1c2a5868f3a62a00a165dc0e489fb100097d17b0241aa19c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨345,103690,0xa5d2ab60dd9f39f000000000000000000000000000000000000a33b74b138adef90000000000000000000000000000000000009d2ddd3ff8e53f800af5052f37532ecd00a9abd9fc594e3db00ad96ed2f751f17400a7f42719952596100abb02f6a5b9b3c000a5dcc31c380b63000a982fdc608aa46d00a35ee8ea9a6eeaa00a5d9e8e3fa461cf009df0ea596efed5b009dafcc4a90a2a9a0095047d41772e8e0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,103892,0xaba1dc9a0e9ac5500a70761d80db67c100a9f8453007efab500a532f825d1e3ddc00a90a56075ee817900a322178d078b2cd00a5d4cb654e78d12009f98e5a2f1ca3aa00a310931f65b7af90099ee068130b32b50099e9236aa7a258a009105410f301dbc9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨278,104950,0x9f42e331ee37e35009f4d2716dfd4684009f53e503e25c8b1009b763ec7518e2cd009bb010d8cec1caf009bd102dd0db5f9c7693d060f577853ba0095e39558ef7c1b400973e419805ad42f00a904e194e656d2400a34440694d027e200a736d7b7956a14000a174492f209e58500a541d5e6d7200c8009f587ce07ad937c00a31253a0a2cf0a8009be5eac9b96930c009f2d1145962d1cb00976d0d9b9d934f30097234898e77758f008d813792c9ab01a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105733,0x9b8c9647b2bbd7c009b97f847b43492c000000000000000000097e97c8fc66049100991707c3b53185b000000000000000000091831657996e4c2009355102ba193fd800a53e23c0f0b9fd6009f87911699c615700a378fdfbca123ec009dbfbb49aeef50100a186bc5c0cb5454009b9fe5943fb3c30009f545f204d5a2c500992dd8e0d629943009b96eca817988040093d8ea8d0a20f3400938bc53a495c57a0089f463cfb7276ef⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,105688,0x97f7b55bf39f548000000000000000000000000000000000000955121e98c3ab600000000000000000000000000000000000008f473a63c40a1d300a1867627c0d1a0c009bddb5d507f4e72009fcfc3152617421009b1233339517cae009de42940dd731520099013d3ac920ae4009bab1ce91317ab9009576331fbb8b9c6009902f6629cd58ac00910913ebeb263c5008fe40b19ce3b9e500871c378079eb852⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105743,0x9de7b1d9db1944c009927fe999025fa2009d214a208466bdc009753490e500fa56009b2cdb75a0536e800953c1c73a959ee700990554073b6075c0091b982fe04b625c00952dc700ab85a9f008d0d5c049066f0f008d1516304bae02500830c00ad6829e73⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106389,0x91672967415a93f009171dee651383dc009179046fbef48fb008da69fe3280e2d7008de2d770e947f96008f02711608e6cb5008700b40a50804a000891b8bb3cdfb7660089694cf77ba1f10009b2e5c9a790d49700956e1f7bdf5ecfe009963a1488bd506c00939f202acd0987c00976c8a72f7c5f6b00917dc0035a6d149009534acb9d6436e6008f0d237a7caa222009154b5d19fef0c900899a9dca07280a900892f295c22e6a11007f8de0e56670e01⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106614,0x8dac0399e31703a008db83152fba7e5400000000000000000008b06612fc23385a008b2b031c15b8e2c0000000000000000000833c407da63f29700855b086488db7010097633b9311778160091ad0fa0a130f450095a0edd8c55abfb008fe60f9a2a91a560093acadafcd4be13008dc08b1a7abeafc00917291a819685f5008b42ff5b4f8dbb0008db61b51ebc79ee0085e8bf111732f8200850fbab03ae0ae500777a23942789d4c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106403,0x89f53074537659000000000000000000000000000000000000087407467e593cec0000000000000000000000000000000000007f5c7a02b43935300939487b70959e42008de86c3caaa29570091dbdeba9049a26008d157f12239ef60008feab191ceaca39008b00364ab5b0681008da83a9f2a37d3d008767bf9d89829a30089e6ad054dbb7730081a66afe5320a3a007d1a1b5032a80d4006ffcf79ed5716cd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106764,0x8fcab826523a517008b1483994de57e5008f0bf45ceadfe980089373fb66553fe6008d0f757bfd824330087175b6246a116c0089bff5619b5644d008361b8e62df5a540085bdc718e2edd98007b99815f741769d0073eb86ea77dd95100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108738,0x81f2f9e5c1ef02900830667808e95a4b00830db7aef6dc94e007d9d2cf5f691e50007f0ad8c8d23dc37007f288371745e92d0071fa007e0d6754000773561d5f32a97a0077a78933a153804008bf5fee6031e50d00872c47c7a21a41b008b1dd9cb66246960085475e0a476aed10089138b697180f2c008312b3598c567a200859d0a9b3418af2007f3b4161f7f1ce800813f417ca0eb9550077eb05de43f032b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111477,0x7dda4e807cd7381007df122936b0b1ab0000000000000000000797e36d71b83c450079f1b26a6eb93f800000000000000000006d7d2460bad57ca00733f06756ac47680087fe774da1fbe2000832e22521040a1800871acd3dbbf49eb00813f6b5527b2da700850761a190fc93a007f0023dad43ff020081812efed5df632007b1c6f4abc6ba59007d43d70d360a7690073fa53d6e5a91700000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113413,0x79c4a8f8f4d055f00000000000000000000000000000000000075905031cde54850000000000000000000000000000000000006989059677ddecb0083eb445a3f4420e007f209f5abdaacbd00830b7fc571fdcea007d2ba28ffd2d412007fe94d6121ed56b0079d62a7cb958444007d6269927ec245e0075f82823045a3d30079350273352fad4006f7d63288bbe9db0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114712,0x7fc92278404311a007b0b3ed37bd3683007deb91c1145244700791180e671f22a2007bb93ae6718651a0075a16a69b49303100793476472a5713000718e2bb6c89aea20073ea366e48389c60065d5d93bfde0a5f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 119873186277552559762051263592911296313308843933444457689127846

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

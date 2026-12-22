import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,40,31⟩
def factors := Factors.ofNum 5109 9152 5740

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d51f6ed0d9a1c7600d51f6ed0d9a1c7600d51f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨396,65538,0xd5c4c3d069f66b800d5c58233de628520000000000000000000d72447e5fbb923700d726dbf200afdc90000000000000000000d7411d132a684a800d754ece8a72e8d900d907d8ce72bba3500d50073a1eca6a5900d9602a24c2b601200d5566d7a11569eb00d9d561a2e31677700d5c603e9bb98a8400db37ab2dbe320e800d7287ec9964db0b00db94d3632b3676700d7610ce9d3481dc00dba5540fc65a22200d123e7573c3ed1e0000000000000000000d7f4e137563a50d00d7f5b5ea724b1570000000000000000000d94325d321db43000d94607388f66e5e0000000000000000000d9621cbf0cfb69c00d9783eef8e60e8b00d7419756a756d3a00d71bdfcb28ae4c800d7ad337054373e200d77af2cce62d91900d91de7466253f7900d7f646d39f6d90b00d97b27bc5ec0ddb00d947db25688d38d00d9e91c3df85d1e500d985cab0dda577b00d9da4c5454e56ec00d313704c804d175⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨513,65538,0xd71d70ba0e184d5000000000000000000000000000000000000d5f4d093b113ff0000000000000000000000000000000000000d3b181336a782bf00db1f06aabcf255600d707b9405d0514100db36f8506d6ad3000d71bbe4c3b5bbd600db42e684d7aa25a00d71e5e71ca0138d00db34c47e30ec8d700d5fd2cc958cc4b600d9d1d2c0d179d4c00d50232035e034b800d54107538a8daaf00cd2e43ca9b22c20000000000000000000000000000000000000d93bbdeb50473e3000000000000000000000000000000000000d914b6d6ae1ece9000000000000000000000000000000000000d5daf4a8aec169e00d96219e089c069d00d923edcfbc513ae00d98031cef52109200d93a032aed8010d00d98f9c60701779100d93cc77e943575500d97f27cd0578a3600d9196258a6cec1300d920ae9966a8d9500d71bc70861ef42b00d3792a7faa9a0e800cf43504cc53f425⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨454,69537,0xd967686261e759100d917c4c306e534500d94a4f07a292f5100d7f819481059f0800d918cb46cd4295e00d793a7279c2a49500d7a3c5c5951209000d707c62beffb96100d5c8b493ab5fc5b00d365361c71d4dc500cf82192db91efbd00c9b552652948af6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,77332,0xd55dbbe18568f1700d564e0315d0a45500d56990f9cc89f8900d34458f673eb64300d369a5954063b5100d37ee641b03ac3f4ecb99e37c35a923700cf2dfe593199fd200cf9c9223c01c2ac00db8d0d963163bbf00d74dca1b51b61f800db4449e3c89179100d70a4be4e5f3b8d00d9df3798761cb5700d56cc30fa82b77700d92eeeba6dd3a9900d38c62b6844e64500d70ac11a4acfccc00cfe03ebe54cf1cb00cf0d6278751387a00c58f8053a5be28e00d55e4850992164600d5656ca070c2b8500d56a1d68e0426b800d345085ca00459a00d36a54fb6c7caa800d37f95a7dc53b974ecba19aa79faf2c400cf2f29df80aead800cf9dbdaa0f30db200d9f26e0af3ab51500d74e3daa8d4d14100d998da3c426286c00d70aaa86202765600d92f32b257ee8b900d56d4f7ebbe3ea500d7819e4a0b47dfa00d38d121cb06759c00d556248839b7df800cfe16a44a3e3cd200cd46f92329da21f00c59424d7d67ffbe⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨530,82832,0xd30ea0dba14a69300d31408cea7c1a1e0000000000000000000cfd4a72e2600fd900d103c4cf5d7bb120000000000000000000c93d85fdbf8c8b900cb78f09a07d46fb00d970691729b486d00d52dc849caf79ae00d91851e3c673ec800d3bf23d69b6b5df00d77e8b3363ce7d900d317c6fe0abc07900d5bdcc08b96527e00d11498d665fd88c00d369b6db0ca76aa00cd1750a8690511f00cb2203e863c8bfc00c1c9902910d139f0000000000000000000d30f734a422078200d314dcdcf770bb50000000000000000000cfd63b3ef09426f00d10495dfacd75e70000000000000000000c93ea2810d3a36000cb7a43ea4f2843a00d7d0b064620116900d52ea1d915f808c00d76344bc3405b9000d3c06c5c05248fc00d5e67dcfdb7582e00d3189c278e243ea00d51d0cd2daa5d3a00d1156e5cde96e1900d1d17ea4496f74f00cd18168bd2e989700c977902f5220f8d00c1b80869eba9a55⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨563,86398,0xcf7f79be16ffebe000000000000000000000000000000000000cd41685e1db8dfc000000000000000000000000000000000000c7058e8a9c152cf00d72328a33482bc800d1d5377a004468100d5a7e860b3e043600d14babe827cb8c700d5123f7646be8f700cf85e30484fb7a100d32b53f9d099b6600cd5f984a8ca0efb00cfb5e4e90d1c41b00c90cd33724694b200c74da2d8957167e00bdbe0a8151dfcbc000000000000000000000000000000000000cf810a2558e0468000000000000000000000000000000000000cd4298cd11a12da000000000000000000000000000000000000c7049c373cbf19f00d5705605480861200d1d72d2d799347500d50d850e1be1d4400d14d0bcc5216a8200d35dffb9bfa451f00cf877761a0d74f000d1805f6398bd75900cd60d80cef8522200cf1b5f3d7ca17b900c90cd6a0dbe06ee00c5b3cad5b050cce00bda1bfc64fc9272⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨610,89254,0xd3061cb1c3a568f00cf4a8e8dab44b8a00d17220b7b7548bd00cdc0c92576397e700cfc9826ebf7fddd00cbef162c2addce200cdd312702b5723800c98cd445d6e7d0200cb2bf7e6c45aff100c39936e36b21c9300c1b69cd622e2ac400b94b9f4a21d2527⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨496,92219,0xc908c180d7aa0d700c91183f4caba0b600c91744bc338ebd800c5394dfd3f6c91600c5716b33cc9e7b500c591644e0606e894ebd1ea2c4ee4790800bf6da3be76a3d1e00bfec509985e817c00d10cfe8bdfdeee100cba6423b474eb2700cf6b7efe0cbfe3900cb12773340e483b00cda7138eb10c82400c91b30212cefc2700cb8a26db2b6af2d00c5a5ae46fbf8f9200c7aa3e0ba32fab900c11cebaa25e405400bf248b7900dcbee00b5af39dd9fb524b00c90b0e842cc595f00c913d0f81fd594000c91991bf88aa46100c53d5afb015df7800c57578318e8fe1600c595714bc7f84eb4ebd337e29cb0e8b100bf749c689d84b4f00bff34943acc8fac00cfeede33b97d84700cba942115b638b800cf508d5a536486900cb147702dbaf43d00cd89e2b5677458500c91d7d24820b4b100cb73200f382ed0b00c5a9bb44bdea5f300c79cdc1e0aa0ec100c12067ff395476c00bf17a5ea82cb41800b5c002b0e349abb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨524,94613,0xc5295dd2511395e00c532d4a458c29260000000000000000000c16b7b9ffe87f4700c1aa08744cd98870000000000000000000b9bedcda3e53d7600bbd95b497a5ab2b00cd3e12f3ee160b700c7ee0a80c38439900cba2eed927067c400c738a1ebcbf7f6300c9db41c4e2bf71d00c5396cd9368c87d00c7b81fc45024c1200c1d3c8161476b7200c5052454b94dfd100bd569a93972cb7200bb71c60ce7efc7f00b3074b3c7171c950000000000000000000c53566f13dcb54e00c53eeb6237a1d490000000000000000000c18052bf3a5d7e400c1bf32b65f253a7000000000000000004ebb17ce4dfda955c00bd02418ee0511d300d10131533d83d3300c7fe9d2adb8ae3500cf52bf21968e3e800c743770905a1c0b00cd804a2e3358cd000c5458cdeb7716ca00cb63e1afbccdb8000c1e927197a20fa000c7a650c103ac1f400bd6cd6b42a21b0f00bf2aff246f8ae2b00b32e3cf97a42aab⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1160,95648,0xc154b2d8dd71277000000000000000000000000000000000000bdc7966fb9317c6000000000000000000000000000000000000b768e3a1729862400c96830bdd4af31c00c516748bbf49c8500c7d6101a033dbec00c35d8149a50d4e300c7093b28328d8a000c15d24a60c97ff500c3edeb82038752000bf037e555ddf2ff00c12d14c25033d4c00b9567f14573176400b7a0c44743088b600af063e1fa9ecfba000000000000000000000000000000000000c16f7563e893cb2000000000000000000000000000000000000bdf93504055ed84000000000000000000000000000000000000b7e6e162748ea0d00cd233f697ef9a9300c52832226e3082100cb7c1705089eed500c3751b9df6dd5b300c9acedab01c0e5300c1781d252b8ea6300c78f616e20da6b300bf1cf32caace62f00c3e6e7923db3d2000b99359275e7945200bb50feb59f33e8a00af75137af894b6a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1287,96016,0xc9454300a8892ca00c155f4aa8c6878200c7a6c38b4a8940900bfaea03142f527600c5da1245570762e00bdb162aeac0870400c3b2487b2cfa9d600bb3f78e7af8d78400bff671b03c0dc0b00b58f73b8698ef5100b74fe13bae96bd000ab71cc3e6f2f60b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨734,113145,0xbb8d0262fe1ea8200bb9be3adfc676fd00bba5a983a803cb400b795143411136e900b7db5cc9c92046500b901b45bda4101f4eaf89bfefa23c12700b1bfb2ec625e0e200b32cf777ff9bff000c58da7b0adffa2000bfe5b5fccd69cff00c3b6c4530dd469400bf0106bfa059c1700c19ed809ec8cc3b00bbac51ff5a6b5cf00bf4039f7731e9ac00b90e691cb7d771800bb3696a2630949200b35c29bdca3d24300b1ab27a6301314200a7d6bea802e1f67⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨288,110908,0xb7b2d065f7e955000b7c1abe37a6d8b00000000000000000000b3dd0d14da1a66900b5163497642d1090000000000000000000ad0ff61a09ecd0700af1932b85bdb86e00c198345f334e94900bbee2c6a3e7df6800bfcb9496db6009900bb0b4fa74766bc000bdbec7a552a6fd100b7cc0afa06069ef00bb692fb2b73623300b530ac3a370bb9b00b78429a4e33234800af9a67c26070fb300addc0d5fd9f168900a3fe453996c6030⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,109451,0xb3f295f13dc3587000000000000000000000000000000000000b12b78b87bf5ffc000000000000000000000000000000000000a9a02895283e96900bdb4d823853f1be00b90816bed7297ad00bbf31c42078b16e00b7227fd330636a300b9eef8e9fab416000b3ff5690d0854f500b79919e075effd900b154182192f814e00b3bf73af806c47200ab8d8eed3662c5300ab06784470ce390009ff1b296b7dcb3b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨357,108891,0xb9e50a0c35152af00b523a17125671cf00b9162ca272bf0db00b341ddc3728256400b713d8375c49c2500b119efaf19355c300b3c00b1e551c4b200ad6278e715aa2ff00afc98887309e35f00a73ce372bbb046500a7026d401bb02d2009ba46e487886f58⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,109798,0xad16bcef4f6681600ad20b6f29eea68000ad274459b28598e00a9154aca522850100a9476aaef8e173700a963fa1f03b36224e9fb4b3545d87dc600a31673855c874e900a3788bdbd87fbb100b70ffc4b044bfc900b1432719304813800b534362eceaf43000af5f35ee5000f7200b32aac7c1be342c00ad2bbb2750235b100afd051a54c8b51600a97619b2834e86700abac493f481cb0d00a3b494d18ac3c9b00a1f402943d8a99300990bc4be8de1ece⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,110853,0xa930384b3beea0a00a93a78bebbe314d0000000000000000000a53e354a7e5f6df00a575e02c4fba30400000000000000000009d4cb64eaac4833009f6196d886f470400b32a223bc154cf500ad5e240cf3b06e700b14f0b0de1264f600ab79af3ec8d9ddf00af43954b94dbfe500a9419f89fef288800ad000756fac046200a59b098ae2aab2300a9054034be3be6700a102610bf1b08e5009f2e3edf3b8c01600953dcd83012c30d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨291,111097,0xa557f1218989afc000000000000000000000000000000000000a18afab5afa216e0000000000000000000000000000000000009b066d616f742ac00af469312ed8c46600a97cae6325ef53100ad6ee43e401c49300a79b29c1af0e6de00ab6417799ca48c500a560ceaba5e34de00a91d7c1f3d48dc700a1c32250729ee4d00a52b4113f1a828a009bf909a68c5ce78009b5c0e517eac3ee00913ac896ff17bfe⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨316,111249,0xab69d9c16b9c96600a5a2a54110439fc00a995ce42efdc7a500a3c34484be148a100a7883b562671a3800a1804f5c012ae3700a5354b694f5892f009dd2c33fd84dd4100a1322880310c9b700979615e1164fd3e00975d12c3fd13ba5008d12d650781f0b7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,112288,0x9d79887929b7203009d8721df5f11fbc009d90105b229736200996f209f5d324b50099b1216d814b4750099d6bcff32319e74e9126da1d7efd90600936cb53f56d25e10093ea6a2523e904900a791fc86dd7c55300a1cbcf1d8279f0300a5bd42af86a55e8009fe829c61c0df1200a3a51e2278a8260009d96261f3224d2e00a13f37af439d79f0099ee9a4e968f299009d20053489479e100951bac8fa6bf84600935ae9e8fe8aaa100896f04e7be2bc3d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨229,113192,0x999c26784d7a8f40099aa1192d489461000000000000000000095a861c734948300095f1d802629c11200000000000000000008dcac359df35b6c008fd7e8085e46c2100a3b4c91a9980b2f009deeb8a62d9f76500a1e0c6fe0aa0f3f009d054a586b28d27009fc6b45cb10f6830099b3c7657dfb8be009d60aa997ed25b10097117081afb0aea0099623928a25502a0091553e965ca021c008fad25ee920e0fd0085bbdbcb5b8208c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨248,113188,0x95d3cc85798cd520000000000000000000000000000000000009309b72c6a103cc0000000000000000000000000000000000008b6da97f13ebe15009fdc0d8c771c5bb009b0c1f846ed04ba009f069276bd5d51b00991c61fc45583cd009bf4c5ad4ec942f0095dfd23e7cedcaa00998b36278f9c61000932ee19c00f792f00959a271fd849471008d5544d2c35ea82008bf3d8c7c104a890081be672c8803ccd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113092,0x9d07674f737aafe0097270dc43d00556009b22bdb15877d340095392259946f90a009914f08bd940540009307225caa93f060095afaf8aaf0a298008f3d72b030daadc0091aa048a02e17f800891c540116f8bb30087e76069257e9bd007d730f6dff48710⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113676,0x8dff244be62f484008f087c32d2c2d62008f0e6f1fc9401990089ef91ebec916d4008b2314c83f94ccc008b3b8eb20dce68200811ae4cb3ffa63a0083d5156f222c44200853c9e255f24c6b00991d0856bc7b25700933e146527c7b4a00973776b0a0b5b2600914d2a31af807710095230f9a8bc2fa7008f125fa739635d50091b48cdcdb4936b008b4af0847398907008d869e53e11b3f9008570ac8c578bdc80083115640258279700750c0e6d7e6f9dd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114285,0x8b070b2d8712126008b1035f53284ef0000000000000000000087039a4a055795400873400d7e1057e000000000000000000007bc67355b3847ce007fdb70b00d238e30095244f8b2dbda67008f450aa1eb7035b00933de341e617b0b008d53139bd462b96009128aa89e29712d008b1684f07b29466008dc3b94b050c8ff008753ce6dbb8f94e0089b20d0359cd05200817794c59e4cd0a0079b00fd3929fff1006be5efe9635b966⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114379,0x87138b8a0c14534000000000000000000000000000000000000831f12214b1f65800000000000000000000000000000000000077c24f1fc056401009129bd5cdac88ed008b4af21d5d65ad2008f43a4ded5d6dee00895938cf3ced172008d2e1f6409604fe00871b204b0d379740089cb6635994d06000834ed091045b6310085b1dfdfbc304d9007d14d4a2cbef5fc006ff55ab03c47a7e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114844,0x8d2d58c848ec4d400874e5fdcceb5643008b4563927b30c58008559ae5f3a813a400892ad5f8c016e5b008313e5c5984afd00085b27b1f4e4ca3b007f228d087a41008008161deacf82935f007505aba9cdda32b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116865,0x7db2ec83f70bdb3007dcc6fba9417a5b007ddae1b9167346700791a2785152e58900797d26271074db40079ade2ce4c6368b006b4354c0e955280006f8b62a4c611cf800710ea2cff7f75aa00892760b47b3575b0083454dd1d4eb52100873722bb381ec6b008145c8d3c28fe7d00850f79fe43b7ad1007de4b97611f5483008162893d017d5ba0079ccacf44e17bb7007b9132490e18e28007139c275d2b2b480000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119844,0x796e766796680c60079837f6aa94ed30000000000000000000073a7c5e3f23d70000752df59dec685ff000000000000000000065e717e4f56487c006b97b580cdeeafa00850de8f5389000a007f2604c58dd4b9e00831451c66c891c2007d1cf7802542032007fcfce5ec1d48e70079916d0dce5c94e007d23d811cbfa54100756565db9919a34007761d0e23248a68006d438a02fad54560000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122372,0x7532b841d45288b0000000000000000000000000000000000006f7b738690efd1700000000000000000000000000000000000061f64682b8afbe6007fd0a4b296570d10079f5833b20e91e0007dd12d64c9f3bbe0077da28deea46bec007b7ba9daad32d94007541986055426a60077d24cc3e1acc3a00710a2a4ae31f33400732c1766624c5580067e7682079a65490000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124431,0x7b7e231769e68960075996810e9eedf900797781aa8c79ffe00737adca00b5618400772a4d1c776db7e006fed98742074d0400735f7bd177676ad006b5a52a33f4ae76006db7779a7112685005f2c3ab8428f2000000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 45052329047903187276201288218008982902996737058973712559519792

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,31⟩
def factors := Factors.ofNum 4291 5303 4473

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨62,65538,0xd5cd74a75afdb3c00d5ce330acf69cd60000000000000000000d72a54986ae207600d72ce8a46fd8c080000000000000000000d74a46431f9e81c00d75e16189c64c4c00d90cda185cb95b500d50545826346cc400d966d7fcf97d7f500d55cdd97b18eba400d9de63fe2b81dc500d5ceb4c0ac9ff0800db3ded283190f7d00d72e8b7c057694900db9e3feff9baa5c00d76a3619c87e54e00dbb660f5c1597d800d1a9eb93b48b4c70000000000000000000d7269d73b11fb4400d72718b2a2a50e70000000000000000000d77caaee824518300d780017ad1f24580000000000000000000d7a4077c41bb0df00d7bdade03775fd600d57bc0d5462ee6c00d54dd210b693ba900d5fad29321b6e3b00d5bda1428b72fba00d751b0115c0629600d7276caa14eff2000d7c03b13dc7ddef00d7821fbeceb6cbd00d9221037c618afb00d7cd608fbbfe55f00d91eddc5691ae3800d1d537a32c37574⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨80,65538,0xd72c2acf90948af000000000000000000000000000000000000d70b216fa542c27000000000000000000000000000000000000d3f982b122abeed00db2b3794c295eb500d713010b4d2a83b00db44edd7a95500c00d728aafa2cb5cec00db52eac66247c2900d72d1ce8f6b970800db474385273d5c500d70f633cdcfc60800d9fcd8ebf02691200d5270fcd992598a00d5f04e07e87b3e000cf12d2df793c1c3000000000000000000000000000000000000d77f3c522dcf6b4000000000000000000000000000000000000d754a5bba51de56000000000000000000000000000000000000d53f16724aa4bb100d7abbef00a8f9f600d75f60a3f6c035700d7d1242f580cd1900d77af83524e3c3d00d7e5efed505126e00d78075c2effdd0300d7d663ec96b3c5800d75a28acc5f345f00d76d1a3189604c600d575dc65eef19b500d35276dfcf1e7fa00cf52cbbb999b7de⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨197,69130,0xd7bde717c10881400d75b68d76c4633400d79d1216dd254a500d73bf02d3b6fb4100d763ea5af7b938900d70171014eb3d8e00d710d24f57d2dd900d55d410b12baf5a00d53b578eefcf3dd00d30bd537192693f00cf947432cb6a57200cb03cda6500253a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,76436,0xd3dd6db8968970e00d3e689d6e12e0a700d3ec85820b6157a00d1d80c61da3432600d304b7b033cfc7d00d312c99754be73100cb6dcfb5ffd112b00cde86beff8cc07a00cf471ed10bee6b900db01833d6ce886a00d5b2acd5ffa3e5300d9aab732bae63b500d5607e7acc9e93000d94251e125d353300d3f09906079d20100d7a672c0afb54af00d31bb73ac22034b00d58f79a2de341e200cf79dc99a3189bc00cf23ba2c5fb329d00c58b128ed7c37cb00d3dac1be476407700d3e3dddc9208a0f00d3e9d987bc3bee400d1d498d95172ac300d302fdebef6f04b00d3110fd3105daff00cb6108ad2f6840200cde2086b90979e500cf43ed0ed7d436f00d77650be3a4f6cb00d5b0876571361ca00d7375ed770f4cdd00d55eb916194b76000d5d7e6713704a8500d3eded0bb877b6b00d536cfe615fc67600d319fd767dbf71700d3275b4dff55ded00cf76aad76efe67300cb942c184adfb8200c5790522eac5338⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨460,81629,0xd189b93a26b18a800d190fb3ff29e4d20000000000000000000cf694c6f253d6a000cf8cb16c836c3cf0000000000000000000c92214b869a696400cb3cc439d758aee00d7f9e041b4e36f100d3a09c8c3318ab400d787a25c3076c4200d33aac57c20205200d711d76b2601b2600d19600a2f7fddce00d54a51aeb37a01d00cfa40ee07ef7fe400d31b095d332a73b00cbc858ec911353200cb187978b8ccbe800c1de30322e156f10000000000000000000d184b5b6e0589e800d18befd41aeecd60000000000000000000cf62f87d85232f500cf863a103a08ca20000000000000000000c90bf10719fd76600cb30b67eff3124a00d571570230ff54300d39c3b0ce080b2100d51f342a8bd778c00d337301aad921f400d392e5c8698395100d190efd3cd4050200d1e86ebbc245fac00cf9d810ad4c788400cfa492da28b620b00cbbbb10a160ecef00c7964ca8b98b05300c19528ff8195275⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨471,85212,0xcf25e5c79868626000000000000000000000000000000000000cd0249e83a0191b000000000000000000000000000000000000c5ecfc0f7cd05ba00d5a771b72f6d01100d15710869da0af300d539646abc9ae3500cfedefd128ec06d00d39ea5f5b9eb52f00cf2a70d0a25c8f400d1d236755b98b6000cd182f4464dd99100cf655d00bd9637300c7d396954f8f69100c751f1fcce621e200bddd4132aba8f27000000000000000000000000000000000000cf1f248e2c0c399000000000000000000000000000000000000cbf407f04bf9183000000000000000000000000000000000000c5b89b285203a0900d336128ea157a4d00d150f053350748000d1cd3771bbee5ad00cfe457e349d685100d1322ae7239bc4100cf23a3e8ba51ffe00cf5a3ec61b3a86f00cd0fb368e4d11fe00cd0b30b80d750af00c7b633bb630cda100c3ef0aada94c99800bd880ded7aebfeb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,88249,0xcfd0d3bf266cdec00cdebf9cc413806100cf4d0647a16412c00cd52824cfe7389a00cda41b8bf7c917c00cb7cedebad5ee4d00cbb9545e4a5764200c93ab05290e785400c92a655bf082c4a00c35daaed739b28f00c10dadd75ad458800b93195edb6a93a0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨319,91359,0xc7a6ee7d26b353300c7b469437f0101e00c7bd43a24302fd800c5039505f8d7e0a00c53014c0ea1cd9700c5496f9b26207216ebd06ea92877030e00bf427789af4e96900bfaeb5847c3413300cf9e7be673c17fa00cb4677250ac1aa000cf1afdcc4106f2a00c9ad60f6c664e8300cd4e35a43525bc100c7c34bb25837c7200cb3dd69d60de63200c5598677e14ead700c76616771a1a48200bff0f4417623b8c00bf149ef8f3fc17a00b5b34673b33ba0200c7a7f8cd28b5f6300c7b573938103a4f00c7be4df24505a0800c50483246868d4700c53102df59adcd600c54a5db995b16606ebd0c1996d991cd000bf44279386d14cc00bfb0658e53b6c9300cf0e4f2ee2c7d3a00cb4722fde5da2e600cd7376ed610df4d00c9ae46b84e311ce00cbb90f7455cc8c100c7c456025a3a6a200c9a8093fd1a8a4c00c55a749650dfa1700c5ea6a4ff4284a800bff2a44b4da66ec00bd761ee97200e9800b5b7be73657219f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨383,93805,0xc3ebc9b4674165600c3fab5e2391affb0000000000000000000c1396b59f1f649400c16bea0ff12b65e0000000000000000000b9c26de1b7fa7a700bbb2e8d8a2bd9bb00cbfb8dd8f86cec500c78b7540a8cabe700cb519360a194c4800c5fa25d53babf6600c9848c621a2e08f00c5028d2b30b403200c76f7f346236d1800c18d966156e369400c3c5603abf8f86d00bd34e9898d7ff5400bb85836ab16840600b32522e6b1497e30000000000000000000c3f7464899cdfa600c5031c4f7e2a5840000000000000000000c14356398afce3b00c175e8069b5a7ae0000000000000000000b9e17c722de7ce300bbc72382feee6c100cf232b13a4239c700c7936f024a3d59b00cd83504f866367900c7023ed75b431d100cbbdcbf12e7981500c50850a29f88deb00c9a5a4ba620f55400c197a0752963d2d00c704168033bc7a400bd3f2f9773c146600bdbee75f91bbd4a00b3252d6b091bae3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94810,0xc123d9c82ef1ebd000000000000000000000000000000000000bd96acf39e89065000000000000000000000000000000000000b77517fcb1498cc00c9297aa736959db00c3cd7fe479e8cd800c7883cb3e68719b00c3250cdb9d4075b00c5c1725093386c100c12ab04d96fcd8500c3abdf28aa5581d00bdcadf807ce00b400c10f378e6a2eb5600b94612402e1262800b7c9f14582714b100af29c44767d8b65000000000000000000000000000000000000c131f0be72ff57c000000000000000000000000000000000000bdb148b3ca3eb63000000000000000000000000000000000000b7af6e266369dad00cb554f3189a879100c3e0083fa506ec300c9c20765882651a00c33160fedbeaf2900c901d5703134b2200c138dfa707fafec00c5eae9f1f02e4b100bde60a1e82c7fe900c3372d85ede3c7200b9675ae51c229a300bb06b524fc20b6300af823163a8a32dd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨926,95114,0xc78b1e33c6f338100c11c137e171d5af00c703a44a926065a00bf6930ae38f4cbf00c528085d36e0fd300bd713681fdcac0900c316069a52a628b00bb1724536acd4bb00bf511f88d1dfa7400b56adcdea9d636800b7101fc6f458f5f00ab8661f8ae9aafa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨521,100856,0xb9ccb145cec7b7400b9dbb6b3808a42f00b9e59444c4b1e3b00b7130167ef6d13b00b73e5361e3d991200b757024cb486a7e6eaf6429832a9ab6300b16ca5e4e53402900b1e252859b607df00c33def81da906e800bdaf5d0be75e23900c189d4c651d315b00bd0133b6503bb4a00bfa6c57a35e5c3b00b9ec4cebba5eeb800bd74e43386fe89b00b766ac0ed4605e600b9a6601b0fceef200b3152b85bc9d30500b1938d6fe1b372700a918a3d2b4d3f38⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,101755,0xb715fa7af16a56f00b71e2b9e9b0bc170000000000000000000b35ffa5cfacd78400b392ec534aaabb90000000000000000000ad0c44f7e05513300adedb1ac6902b4e00bf7f93b27b9b4d900bb000256197a5fd00bdd7e5a7c0b48f600b92fbf7be3b96a000bbfadb9892c9a6200b723e09640091d200b9c8ab36d2b742a00b3b4d6b800f0a7d00b718ab33fffcaf000af5b99f0a1be4ec00adfb685fcc9b72400a54f1b02f82b73f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,101804,0xb35a32603f69de8000000000000000000000000000000000000afd94f192922cf4000000000000000000000000000000000000a9b518b3619412e00bbcf6f509858d6a00b732f8c1972060300bb1d737da6cdc1000b56d478fed96a5f00b9346512bebde4400b361d49b212174b00b718945a0165fd600b107e54832fd57000b35b4462e5f427e00ab730127b7c621200ab28ee582999f2e00a166fc1dc767edc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102012,0xb91c55bcc477a7c00b3751a764c4960900b75d385e65ebff200b1ba5cd5962172d00b576c080c1e8bfb00afa7e20916226b000b34ded6bb13b7ae00ad2c9a10c5e612500af84bcb10d99ec400a75ded6e4a2110f00a740a105a672db0009d52fa78fe09767⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,103199,0xabcc812a0b4af9300abdb810c555c66f00abe55af9600247d00a908b519b0f2ebe00a93336e229b5fab00a94b6f2ccca28d66ea12ed3a30d66b0f00a34ae559f0af47700a3b737eae652f5700b55ddefc91384fe00afc406918ad8b4200b3a775777c1a66500af075e4d428a9b000b1bbf07b0d3499700abec1125375fc8400af7cd96027cea1d00a95acda85dd39e400ab9cab0affb9dae00a3f9834141dd06c00a36a64d59da27ca0099dcfcd9df1eadd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,104195,0xa9132f2ca86238100a91b5eb32d1e3690000000000000000000a54f2faa2da688300a580c36477f3de900000000000000000009dedd22b1083b11009fc4020ec8edf3200b1a2b323cc992eb00ad0b635bc153d3a00aff6c0ae82b68d600ab35747a7a0159c00af06f69f108be4800a9211285767776300abcb8a7661472a500a5a1c7e8de6847a00a90f7a7ec053e7700a13e4d23ed25d3f009fdf6b9a79643bd00972e0a28b83c36e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,104345,0xa553c906e7e678a000000000000000000000000000000000000a1c15c7d56adf310000000000000000000000000000000000009b97fe86d4f465c00adf5dbb82654f5500a93e32d71944c0800ad2d6e3defd78ba00a770fe685fc3e3100ab3cfa7cd9fb25900a55b5f58aa8ea8600a9180eda521c80700a1f601d0e93c3d300a54fc1dd7b87c73009d56f912339fbe0009d201be249aa48f00934ec106689412e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,104516,0xab313b06e781fad00a57fc4afeb98f7300a96dd79365c9bb900a3bbded03b40df600a77ec9b63af55d500a19e6b081fda98b00a54c780b9454bf9009f1e60cab1c4b9800a17a2a04972f3e800994ab9cf51905a100993c8a1e1bc3c44008f48715473dcf01⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨273,105558,0x9dc3d69c69c479f009dd280c11f11613009ddc225e4e4e34b009b0014cbc2d4e11009b2893ae2806fd5009b3fa696ee2aa636e932bded610ebda50095403385453fd4c0095a6946beaed17a00a775a22aa6537c900a1cf56ef2d1de5a00a5ba3c8037de9fd00a107fddad98eb3a00a3c58739cf11bf2009de2b22cb86422a00a17d4927dd9ac1d009b4e4ae702a735a009d980c0e965e6100095e53c7cb0a795c009572e347fe0106c008bde5a4a271b12e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨239,106330,0x9b1069e29ae63c4009b186f67779f16700000000000000000009749140f1d008290097789f450ebe2a700000000000000000008ff3bfb2f88f7290091bec1f9ced066700a3bee151f3ec5b4009f126f8623df9d700a3071145f783124009d37833efbe63bf00a10e2a31380071e009b1e05e38f9abac009dd0bada3c0c2eb009798469d7fa23f1009b102461f5b5790009337509de8bfa920091f573dd61811db0089360576350925f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,106247,0x97543a4a46c082d00000000000000000000000000000000000093bf5ec5a673aeb0000000000000000000000000000000000008da2fe0cc2b61b500a10ce9bea898cb2009b487dfc05f612f009f3d7bda1bb7375009976900618704b1009d48af2cd1b3d7800975bb4bf7a8bbbc009b1ebdf7e7a06f90093f23ed92e3c375009755e787ec06840008f581e0d8b71006008f3245b2afe276a00855e6435b7bf3a7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106228,0x9d497cb352c378100978fad3d060f3fc009b84dbe90c3add30095c7740b6a7971900999176cab53f5740093a46786189c06e00975949e74e37d0f0091215dbd12934cc00938883f148957cc008b56744cc335958008b571a4ea87554700814677063c44c36⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106820,0x8fc21ef45195c39008fd05cf0fb21367008fd9de16f8dd92e008bfa3bea898952e008d24954a8ed3736008d3ae4ea0d3705b008399d657f861b6f00872bc4882bd83be00878e9f65cd24ba50099867e8c584d11a0093d7d4d2370d3e60097c8187ee600a12009309554a75437690095ce43664894f5f008fe0296595a152600938069413448bef008d48ea64425e3dd008f9665b402613790087cd522933f06310085c9f70cb78093c007953e6c158ab6c0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107413,0x8bf51ae9e63ccdf008d0257ce2ffea2c0000000000000000000891ed055f70b98600894d02da3c65a0300000000000000000007f5fd7d0c0bd98f008336cae4ccff7900095b20f6eaed54e50091054e8a45b6ece0093f86f989b136f1008f249b62d4423820091fe17e2fa41fb2008d07b126b6d0f00008facec4220b979d00896b4e969fc7472008bdb4c7f4a404f90083dff742be829c9007defb2b21c7832600718ef14296acc06⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107619,0x891875267a0725b000000000000000000000000000000000000854ba18929e4d7e0000000000000000000000000000000000007b6041f0ac3c9580091de168a7e1e90c008d1f8f0eea4b40100911522a3000df74008b412e6b1651f02008f171eca32d53aa00891f4cda1cbd5ab008bd0190db4b5a4800857b1274a6cd06d0087eb1e4907da2b1007f6af6ef899ac34007580b605043e45700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108416,0x8f0395c51848da70089374d25749ceb4008d29ac8f63d33d6008756d7198e25220008b24e623b9e593c008527d3648f47b4f0087cca2c35512ecd008158c5ca23e514c00839c422ddba67a2007799632e830b6f30000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110801,0x7fe8dbe7d6d2f070081021b6f8d6ab58008109d9fc9bbbffb007b5b59bf84889c9007bd0d1be7480d22007d0553602c649fe006df9db2fd974f3f0073354b06b7d4d010073a769f9e0a6d1e008b0d94f4881b9d600854051329142ad700892c16fb6a5d692008353e63bf659aa9008716c487781372200810f20db562b101008386fb8863f537f007d1797ebbfc2b27007dea1b0d37967c90073eae1aac61a0200000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114091,0x7ba95cb80135b86007bc0812acb33e4200000000000000000007711cb678db6f9900777db9ae6e4f0ab0000000000000000000697d08471cb2532006f3eeef02f055b80087019ca5f11cd6000812e42c9f2c3f2f008515769472a1362007f34e545f2ee96f0081ed263125127c0007bcfd6e1e0bc68e007f4b9baf4d25b100077c02c09fe82b0c0079bf6fff5a05986006ffa2e828ca25ec0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116765,0x776f46aa87e8e1a00000000000000000000000000000000000071ff395ea368b020000000000000000000000000000000000006588e89ca2661120081cbb3c25bf57a4007d0af8cfb97fa16007fe32f227b9c0b1007b099ebdb5227f2007da0ff65b85ea3f00778009489fb3d38007b11f3bec0ee61e00735c41fa3aa0967007587d9ecd760290006b7d470a4cb274b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118771,0x7d86cb757fe678b0077c280988465f01007b9327b044f301a0075b6d8bf44352c5007952fae107507a800733182d029868e70075ac4ff0e70395d006dde66cb94b9063007125b3565c26ea20061d5b69824417760000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 268188442849290368208283126802933295008358357818455206383113540

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,29⟩
def factors := Factors.ofNum 5217 9570 5878

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d52c8f91c6088d6000000000000000000000000000000000000d72c8f91c6088d6000000000000000000000000000000000000d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨469,65538,0xd74e841ca675e5200d72797b85b6ccd800d7be737b9466ff500d78a96fa5e9697a00d929611786f559e00d9057c067a43ada00d98a4c941e5070800d955457bee3f67300d9fc47ff7cda53900d99543178e9a63b00d9ea9cb44f1884500d1fd670ba33cb85⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,65538,0xd94296b3042081900d944e6e29b7344600d9466bd0e1ef3d200d909cb64cd4ea0100d915dbe63c0318c00d91cbbb00d7baad00d31e88b1454d0b000d576684ddcd361d00d5f3dbf37d6ed0500dd49d8273e94dfd00d92efda92bfc9d500dd64df75003b2c900d9457b4d7b8a81a00dd7198c2927c62100d94774cab816c4400dd5f6c1dc6b3db100d9211862e3f89c000dd04d79dd8af9c900d720517f478f2f300d7062919812346000cd56107878ac59e00d9438fd0023bf1700d945dfff998eb4400d94764ede00aad000d90abb45174a4d200d916cbc685fec5d00d91dab90577757e00d3243bb4eb4321d00d57941cfafce6d400d5f6b5755069dbb00dba988ec6e6015300d92fd29e3dec67f00dbcd1632a5d91e400d946670b781369000dbde5e523069dcb00d9486de7b63234300dbc829d48b2f96000d92208432df449100db527f6c87f7bec00d721be40310cb4e00d541f13bbffdb6d00cd5ce568b9cdaaf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨310,69679,0xd7965c2c1ae5e2a00d79a87fce2f3e8b0000000000000000000d5e5a7806124a3700d701816b4e21fbf0000000000000000000cfcb3905dcdea5800d1eaf5581a184e600dd4af01ebdce00200d920fe3bd223a5500dd2e4bfc4a81fb800d9038a07c228dd200dbfded214a530ce00d79d647133f480a00db77fb832dbe9c800d70b0a7ed70276300d98ea1f7fc74b4100d35f8a78ce618c100d1cd0059a9d122300c9602d1c599fbcc0000000000000000000d798d36a89dce0700d79d021cb15f49a0000000000000000000d5e8928c7fd0dff00d703008eee5c7de0000000000000000000cfcb1f2a19e6bb200d1ebc91d92b4a1100dbaf53440203b3700d922aaa2b1dd9db00db8b4ba244e0de800d90512d3123a8c000db4e7c3e6534ea700d79fe08760608ac00d9ef9db75aefdc400d70c8fbc7cbe67300d90784657932e0400d360391ded4339500d1291fea6d864df00c945dd5300ff466⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨293,77597,0xd56dbddb4dddf3a000000000000000000000000000000000000d3724a1100ce5a4000000000000000000000000000000000000cd866096974bbdf00db96c91f4a3304e00d755d31e1c88f4d00db4b2b55c888e6b00d70fb7af0525b2200d9e7376e2755b9c00d571c56c31f1a3300d931c24d0ccdfc700d3892e5ac3286cc00d7063cd6ebd9c8400cf6c443396cb5d400cf01d353c9582c300c5548b7237b96d5000000000000000000000000000000000000d5704460ccc2d08000000000000000000000000000000000000d373c00ac1da3da000000000000000000000000000000000000cd7dc92e718137b00db0b0bee4a4f35e00d7589f983574a9c00d9b4bba78931bb300d711d7b3f7a87fe00d942770dcc8934800d574517d21164eb00d7971fdd95a1cb800d38abe3c679f6f200d55f169013297b000cf68760aac033ca00cd529790580ae3900c53bd00327915fc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,83560,0xd7e7ad67ae14be600d53020d8a020da200d770e55d18b97cb00d3bbed79ec5cbc200d5eec69643c35c400d30c99f8ee0ea9000d515010a8ab55dc00cfe2df60199fb9900d18e9766f842ca700cb28d4ee8e3392000c94b734b75d4fff00c100289843c6212⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨505,88378,0xcf397637278e21100cf42f76e3ab334700cf49357f26fd50200cb9268c6c6ea26a00cbd6b0c23dd810d00cbfd989d3b490e246c376402e94f25f700c5ffd87c6bfc03a00c75bcf27ab2d8a000d7169331485fe0e00d1bcecf6f68ad0500d589a3ddc3a0c2400d12f6bbbf458ff100d3e3ad41e9a278800cf4d763f98ac8d000d1e02164dd972ab00cd0b2464018b85100cf1bd8ab88afe2e00c7940b5f72466b400c58df2c4d96691400bd2683ace7698cd00cf3c21843dd689c00cf45a2bb50fb9d200cf4be0cc3d45b8d00cb977ae083031d800cbdbc2dbf9f107b00cd01555b7bb102746c395121a47d540f00c704f2b0f5fa57b00c760d59a6b29e0100d7078a17634153b00d1c008eda51bd6600d576ac6e0ee0db300d1319a901bdc0e800d3cecd53e6a964d00cf50218caef4f5a00d1d036c1509232e00cd0dad70df9800900cf1937e94f5084f00c79911d23242c1300c58297870843b0800bd33bc05cd042db⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨579,91929,0xcb7224259b906d700cb7d04143b2569a0000000000000000000c7e17966279375000c917a461f37006e0000000000000000000c118e19e3490a0000c341d722e70112400d368b2be5c343b200cf1b7b64a1125d900d1e9bf0e6af773700cd72cd330f31f3700d12070fe086182900cb849580d6e0d5900cf1739046ad58fd00c93194bfa6fb84a00cb5f4a5421112d500c3d9c1e35b583bb00c1d3927df9b13cd00b94f017bdec94920000000000000000000cb78b936625c58e00cb83a8f22325bc20000000000000000000c7ed301994d0b1700c91db3c48a3dbb10000000000000000000c134d94f02a248600c34eacd1b6463e300d3562e91b69178a00cf1fad4d8f3d95100d1d38c14238c72300cd788abdd63840200d114a5e478489b700cb8b4522aa57a1200cf0e0651eb1f9bc00c937c5273100bae00cb58844ef1968b300c3e78a13f71fbc500c1c9f24d1fc7af200b95dd2bc64a39dd⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨618,93729,0xc7b58bf46d19bf4000000000000000000000000000000000000c52fe9ff2ed3cc2000000000000000000000000000000000000bdc24ebe43a109500cfb1e75d33943f100cb524ba4be1fb7400cf2141810f07a0200c9b294f7fa6b48300cd4f17c37d789d900c7bfb2b946cdd0d00cb413be05048a9000c55817cac1678d500c793600eb24058300bfc84c14578993600bf05c194ee30b3300b548ecdd95539ae000000000000000000000000000000000000c7c1eb054caf49c000000000000000000000000000000000000c53b0c5570f4f96000000000000000000000000000000000000bdf0e4ba4d9f3f800cf9c326039bb94900cb5a527d43162c500cf14807699365d800c9bd75f0c91b38400cd41a8f31c5f14400c7cc329d54e465100cb369a755e6f38400c563abc39bad1d500c78a965ff94bfd100bfe0ee020ce281c00bf017f92dc0ef3100b560397a3c2cc7c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨831,94711,0xcfa4b2426d4db1200c79bbe004856d9f00cf154548409df8400c705d4a07c4565e00cd3bf326a17b42a00c50981afc4bdf8700cb25b895f00f8cb00c1832fdaa67331f00c754a9ab802337e00bb95e7686fd5b0b00bda6d887372e17b00b13b53fee1bbfbc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1154,95726,0xc10acca79d3454600c11431d581869ce00c11a5d7ca917cb100bd34a7aeca2fc0f00bd6b67d89b4746900bd8a9a10951860a46b550b3f6fd6c79000b771ecea44a203300b7ef936d607b4da00c92da0a0eab1ec900c3d241411ccbacc00c78871c16ae9edc00c323264167764d200c5b5b3501f9922100c11e91b1a54e5ca00c388b984d78b86700bd9e65d52fd1c9500bfa6215170f54a500b91e3cccd9b92cb00b740727a02d3e1000adcb8985f85537900c10acca79d3454600c11431d581869ce00c11a5d7ca917cb100bd34a7aeca2fc0f00bd6b67d89b4746900bd8a9a10951860a46b550b3f6fd6c79000b771ecea44a203300b7ef936d607b4da00c92da0a0eab1ec900c3d241411ccbacc00c78871c16ae9edc00c323264167764d200c5b5b3501f9922100c11e91b1a54e5ca00c388b984d78b86700bd9e65d52fd1c9500bfa6215170f54a500b91e3cccd9b92cb00b740727a02d3e1000adcb8985f855379⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨491,96541,0xbd2602d52a9983400bd2fc3d44815dee0000000000000000000b9661c588f583a200b9a360e7c8976b40000000000000000000b1cf7043e1240b300b3d57e680eaa49e00c54aff5c26f913600bffdc983618981f00c3ab6e075cc8b5c00bf3c263964933e700c1db5367140e5ec00bd36914bf1fbd1900bfb26ef0c32aa7700b9cc436fd8cc49800bd024b2a0a211ca00b5547f8d2e62f8200b36fcd178a1d17700ab01ef45066899d0000000000000000000bd2602d52a9983400bd2fc3d44815dee0000000000000000000b9661c588f583a200b9a360e7c8976b40000000000000000000b1cf7043e1240b300b3d57e680eaa49e00c54aff5c26f913600bffdc983618981f00c3ab6e075cc8b5c00bf3c263964933e700c1db5367140e5ec00bd36914bf1fbd1900bfb26ef0c32aa7700b9cc436fd8cc49800bd024b2a0a211ca00b5547f8d2e62f8200b36fcd178a1d17700ab01ef45066899d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨558,96528,0xb94e76a575cd397000000000000000000000000000000000000b5bee03ecccf4d4000000000000000000000000000000000000af644846008391600c168ec1fca5078300bd15f377e01b48600bfd2fcd7cc4904e00bb59f0ee76c3e9c00bf057072ee2722000b956f8616d4011b00bbe4ea6e76d676c00b5fd14d479e3f5c00b927ad3fe891ade00b14e1e9473f96c300af9385befd7b2ae00a5fe15b5d9ee999000000000000000000000000000000000000b94e76a575cd397000000000000000000000000000000000000b5bee03ecccf4d4000000000000000000000000000000000000af644846008391600c168ec1fca5078300bd15f377e01b48600bfd2fcd7cc4904e00bb59f0ee76c3e9c00bf057072ee2722000b956f8616d4011b00bbe4ea6e76d676c00b5fd14d479e3f5c00b927ad3fe891ade00b14e1e9473f96c300af9385befd7b2ae00a5fe15b5d9ee999⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨729,96367,0xbd8be12aff60dc100b931161e779a0cd00bd0063a6ec84dbb00b77bfb9335cff8700bb1e8ceaef72a5900b5768f0656511d600b905cad85c5d82c00b3084b886f84fcc00b52d680edc7296200ad0fed845dcca1400ab81baec1c09cea00a1a03902ed9b2bf⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨394,115958,0xb358b1b593a898800b366632aade236800b36f61736dacf8600af3f8748c96c1bd00af7c2844dada2ee00af9eb3ea0d2dab046a5c4e178f69c9c700a92aa6550452fcb00a995dd5a48244a700bd7f234a72208a900b7c9b079505609f00bb9b39d13da19b400b5d5c1483c565cf00b9766e9b8ef87a900b37581fb4f8783a00b711670a2ab61a300afb49fc642747a700b1d8e1145eb167500a9d77b285dbc61600a7e99137673b2df009f0351447102340⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,113571,0xaf617e03425c88700af6eafe373ba2610000000000000000000ab5f2e4ce47ebea00aba13dd9f4ec3470000000000000000000a34b67f04dfeef900a5726af1a3b9d4e00b96e7aa7f67d07400b3b5ac8e6aa615e00b791916c377146e00b1cb20422c343f000b5777ece51897f000af77e7eb772005800b31f036656aa59700abcd6223264d6a900af182839ac2540c00a711d78d4698fb400a51c864093349f7009b2bee3f9df54a6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,112135,0xab7da593e05982d000000000000000000000000000000000000a7a628333759f2b0000000000000000000000000000000000009fff93e7f50384900b56ffe01daf5ec900afb6b236fc3221600b3990cf4bdd553f00add3d90673a2edf00b1867f84cacd58500ab8875233aa5b1a00af32ca82abb422900a7e773732ac189100ab37cf7a72ffedf00a30300082fffd2200a13dc483a542aa600971cbb9cdf8bd7a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨355,111432,0xb17fbcb030bb70000abc72549580028200afad0743de9193f00a9e83d1a9be009e00ad9b32c94da5d3e00a799edc828e7b2e00ab3fdc62ce9fe8000a3e4a4bf88cd54000a73420403fd2ffe009d83b5204c4b0cd009d3168e9b52657b0091c4ed0773a27f3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,112071,0xa38183f2ecf41e200a390056cc6136bc00a3998c546733f61009f6a9c17539b3f4009faf242ee1cd1ab009fd6309141ecbbb4695f9aaffc7d3f9500994f751c984c68a0099c7799ea67bda700ad96a50b99b467600a7dd17a22e59a1900abc2809113df7c100a5f9a9d178531b400a9a7a9fc7e1df9b00a3a009f06fe0e4900a73cc731fac5e82009feef7ea1786fdc00a312bb009515a97009b0876a31de11aa009918308e87bac2b008f24938d9d1e508⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,112854,0x9f9484b2cb95c67009fa2f79788f9ddd00000000000000000009b90bd2685b7f6e009bdb86736df3ac20000000000000000000937a8a06d4e30d90095a30899dc79af700a9a882e06e64d6300a3ecc76e89e506700a7d3c3ac83434fa00a3040c97b8ba4c800a5b831e1bdc2de0009fad0dd0729f7ca00a350e36818d586f009d06bf2b463925b009f468dc04a3e152009734d779d753bd800954ed0991ae3724008b56978226811f7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨297,112876,0x9bb9b4c58325c8900000000000000000000000000000000000097e431f51691eb30000000000000000000000000000000000009126265b31102d000a5bd5ab6a3477b800a100c64367b54c000a3eba60ca81d6a3009f10077565c6abd00a1d254ee8a8d250009bc5d1a78ec252b009f6b269f91e3d42009917232c505171e009b6d280740fa96a0093268879d31b98b0091786764df4cc3c008747eb928f19da6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112851,0xa1da99be5c49b8d009d0fb9417dded4700a105f5af91f070f009b1fdb993c0b49e009df00fe862eef6b0097ddeab2be52013009b7d0d122f01cf40095175b9361ba29b00976b135a527b713008dbf7bab4dec464008d5ce74ead04d980081eecf1ec7db6f7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113502,0x93c9ef78969520f0093da203d06feeb20093e4ee3f6be4fe1008fb5536f93b8a13009100c39a28351100091164dacac97e2c0087446b0e1af083c0089a407e4c48026e008b129a1d99dca2b009df76b94d5e7d6600991f897dfdaf8a2009d136738575b28d00972d085421df4b2009b006216436e3ee0093ec15fc5b2055f00977c2e3d4297e46009123d700399174a00934ad6f2c29ebd3008b3b90d611e6ad7008939e6220b9693f007f5b876e2fc10e3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113844,0x8fe553bb273cf08008ff5d650e3e936f00000000000000000008beb3245e16520f008d203cdbbf77d7c000000000000000000083dd815802d299800870d01b9b493430009b04402b0f395a4009528e91b25faedb00991c7b5772bc8ed0093370c195ec7d5f00970a8110e27a45c00910099ec9d3a7ff00939754a02ec9c94008d3c410535a0ac0008f8f01783a19c0c00877e19b85ced84100858a8ebc84079d7007ba6f4f17dea8d0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113273,0x8d05903cd758d700000000000000000000000000000000000008920f4d5c512bab000000000000000000000000000000000000813261d8ba55e4800970aa9a5afeee850091306824944925d009525280f03c6eac008f415132a5d243f009315b1b6481ff56008d0c79da9c787ff008fb0d005983392100894bd3c116909bb008bb52d423f6abfe00835cb506751af36008120ce39e0210340071af2f3dfe1c05c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112884,0x930f605d329bbf7008d35dd6df665e9100912af0a0789df79008b4791341f767ca008f1a86760606e6000890f5bb6111a934008bafdfe39ced874008538c196e7512cc00878ff93b7269d0d007d7067375e5249300775435c4b2ccc53006979381e3bbace8⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113829,0x83cec13981333b70083e7d8fb1dd34ba0083f60e21f093460007f71412a0a43a5a007fdbd09a551d0fe008108236417e26e60073ce0e1c32746600079172f3a7371b8100797de16fb7ae57f008f1177ec64cc89c0089372187974b745008d291c36a9fc9bc008742d71370e14d3008b0fc495b16ee200083ffbc69f73bcc700878342e86eaaec5008118b5a93c04a7e008324afa66a3d98f0079ba9809f00b878006d7bf417882dbf200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115471,0x7fb2f5fefc474af007fc8902e0137cb400000000000000000007b5921abec9c2f7007bbf9181190c9be00000000000000000006f5c0a1cebf277900751fe2e5d682324008b0816e2864d59900852a9ce9071f48000891a82ae3a9f16700833094e6c003b410085fb9ecd37226f5007fd6e270443b4fd00836810ea7546800007bfeb4ac57d134c007f2ad7596a702800075c8878d88185c20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116518,0x7b9f5baecf0b24f000000000000000000000000000000000000776bd703cc81dc80000000000000000000000000000000000006b66e330c95d8c30085ef3a4523fd2e3008116e3ffc4e54aa0085069d644b4cfbe007f1a0076eb4ca3f0081d4442531caf2c007bafad57d403356007f4c451b4fbe79c0077c8463fb5ac83b007b1e88ce7c1d0e3007158295723857430000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117260,0x81c851fcf250f9d007d0045701425e9b007fe05013130168c007b00d25a4c926b4007da694ada9eb166007780a1e4278d95e007b2294eda1164e500736b1dfe80d28d50075c811f5602e9160067ad0aae5d231b60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 14174583123483560497860769930558199395312429561890597084482458

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

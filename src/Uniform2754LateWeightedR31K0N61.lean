import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,61,31⟩
def factors := Factors.ofNum 4277 5216 4447

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨54,65538,0xd5d07906c70725500d5d1376a3b733ee0000000000000000000d72c7248c098ded00d72f0654c58f97f0000000000000000000d74d85b448c01bd00d7615589c5865ee00d90e90a8e9a93bb00d506ee57d3d01a300d969234b869f62900d55f17116dd01ed00d9e18004c54cfc100d5d1b92018a962000db401a7ac2ce49700d730a92c5b2d6c100dba193bfffa5ad600d76d758af19fef100dbbc8ba32ad058800d1da74efaf2860c0000000000000000000d723526ac4a34da00d723cba417c421f0000000000000000000d7789c04af5976a00d77be48bfdaba650000000000000000000d7a098ebc508f7a00d7b9d395a1ed70f00d577e747c054b4000d54a07672de976100d5f5b1e0847fc5a00d5b894a7023aa5f00d74e4ebd1d032c900d7241e3ae39d9a500d7bbe6cb469b24700d77df9ea8632a2700d91f9da7d391a6300d7c944572015fe800d91e71849fc2a2300d3020dcbae4bb10⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨69,65538,0xd731771cadb54b0000000000000000000000000000000000000d71138a32082856000000000000000000000000000000000000d50a25d2d66824200db2f85e64e8e7b800d71700f9b2b1be800db49e373333d58300d72d47441bc6beb00db58a748a7a861900d7326abb7934c9200db4df6f7b652f2a00d7158154065f0bc00db065b0349ff3e400d534c2a5db04ea800d7199863cbf6c3100cf4665f40c5c2be000000000000000000000000000000000000d77f22a18eec061000000000000000000000000000000000000d75643e715a5d60000000000000000000000000000000000000d549fb8aa94671700d7aac4961bd557600d75e3775fbb5fb500d7d0773873a4a2d00d77a17336b7d8be00d7e60206b9541d900d78058ddc61060d00d7d8101e758ae0400d75bb8785a5ca9100d772306b6b3616e00d5803f3f612616100d379fbebe73b53400cf8b57e8c7e38b6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨182,68985,0xd7c1ba57dceac8300d75e799a2b0fe4900d7a1d184ff0145e00d73fcde11aeab0100d769c080cf5543600d70637fdb8b973b00d717c52603467c600d56863f450df62e00d54a2c16578091300d31ffa2e130920300cfdcd6a3ddd880c00cb443e8fa2162d6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨338,76118,0xd3f30851e972f8400d3fc4fb706d530600d50133e7390de6300d1f8afe5a9a492e00d315d30395e7ac000d32457c4884b41100cbaebe534f7b05f00cf0feee32e0bcdc00cf69141c3aac67200db083b6f63d8c7f00d5beb398c27808100d9b822b99149c3200d56c6479ab0345400d94f1ad2f4d32c100d5034757d8de1e400d7bcdc1dca9ef7700d32d8e494c97e4b00d5af4edb332a0c100cf9fa2e37a5acf000cf664672a8a0a9500c5e1bf55450715f00d3efea7e74cac3300d3f931e3922cfb500d3ff49fafd7397700d1f49bf213f611c00d313c909cb106b600d3224dcabd7400700cb9f36b1ab1db9200cf0c0cfac4f47a800cf653233d19513f00d779abf36c8e95500d5bc39d9f64cd8600d73bc38b0f23c5b00d56a5758958da4e00d5e24c1c0c769ce00d501b86e1e8a03d00d541a75075242f800d32b844f81c0a4000d339221f0c4783900cf9bc0fb11437be00cbe6a503ff1f03200c5c95ed1f5f64b2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨482,81191,0xd1a5fa2739b829a00d1ad8460c418f5b0000000000000000000cf8bb48070b845900cfb0eee2ac55f520000000000000000000c959a5d5a61b79200cb6858e6a3116c200d9095b326236b6000d3b5f81ee60e71f00d79d7df04d1ea5800d34d2b58452127e00d723bde79dc152a00d1b2bb516893e3200d5646f9429a41ed00cfc97d96175076400d337d4042dbb1fe00cd00184ad06deae00cb54c251b01260d00c328894b6d5a0050000000000000000000d19ff8d7118628100d1a779d70d34bfa0000000000000000000cf83fe376434dbc00cfa90ec0c7ccda80000000000000000000c93db253ab2207400cb592d01ad04c2a00d57cf8ab03f4f6500d3b0cf56ce810aa00d52a1be6d53dc0100d34909da272e09d00d3a5ef3ec1b4b4f00d1acaa7ec7e544b00d302fe29718707700cfc182e6363896e00cfc72bc45ec13a700cbf049545e6623400c7e10a5e65128ab00c1ee5782c751a50⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨478,84752,0xcf41fdf6d053a06000000000000000000000000000000000000cd207978bd56475000000000000000000000000000000000000c7295ba129f417900d5c6825dabf19db00d171090853a73aa00d5528764036d95e00d10b89ddd3fedb400d3c3d01d41d170c00cf46d051341c9a800d301098eb551e8100cd37e7613ab5b8700cf91f5867412d7400c90ec1ec6f77ec600c7a24bc8dbca9f800bf2f7a03992cf02000000000000000000000000000000000000cf39af734a36853000000000000000000000000000000000000cd161ef57e1239d000000000000000000000000000000000000c70780ebd92ced600d3473b4509bc77b00d169a4f615cd9da00d1e9cafde2b4a8c00d105b525cbc1b6d00d147f29b4466c6900cf3e73dc719cf4600cf7740dbfbad34200cd2d4ba03a53f2f00cd2740b29b6333800c7f7ad49fccf86400c5291ff7ca9a48d00bdea3f77f2791a4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨442,87806,0xcff54ed04365dac00cf0d6c621e7a8e400cf69576dadc9bf300cd7526c00428abc00cdcbc456bac678300cba83ec4e129e5500cbe916ae2b57e4f00c964bdbf3ea091700c952b786bd2a20300c3a689370b843dd00c151a88760d744200b99231f982c3574⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨302,90896,0xc7e23eef2b1172200c7f1421983e7cf900c7fb1e2e485ff6d00c5304c2c396152000c562be336fbe31400c57f7c70205c7f478bd4f8b363745ca000bf8d417727b873600c1080701869822a00cfce3564e4c4b1e00cb6cd1ebadb124a00cf3d7c382a4225100c9e3230508b832f00cd7a58c42b5702700c900eae9016c6c100cb6d076003e348600c591b9b61d406a600c7a9148de99d13800c1300d6aa0fef6900bf68ba41789ecc100b7265acbebea3d700c7e36fbeeaf8e5400c7f272e943cf42a00c7fc4efe084769e00c53160fbe73899700c563d3031d9578b00c580913fce33c6a78bd55d333ff1003600bf8f5178b7f4b8c00c1090f024eb645500cf2a88a1ca3da8300cb6d94069bf0a4800cd9cae940a8f0f900c9e427d82644f0600cbee5ee3a59572700c9018350e16025b00c9e1fa1e574f84500c592ce85cb17b1d00c71f82305a984e700c131156b691d19500bde28fb728ee56c00b7294b0037e6a3a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨371,93271,0xc51f4c9a37f812000c527bd1b9999c490000000000000000000c179cd753fe460100c1b3d96127acb7b0000000000000000000bb2593bd14e94eb00bd11a8760e15cf700cd2101d35a12d1100c7c36f582e9908b00cb8316e080c3e7400c72330c71f66abc00c9c2350808f620100c52d9d3a243da7500c7b0ae4b1c7f19a00c1da883bcfcdd2f00c512fd5547cd15300bd80e3d1bf241b200bd0430b02cc556900b396f96a487842e0000000000000000000c5265d9634a0ab000c52ed19dd37fee10000000000000000000c1862ddd2b9069f00c1c04ffa402dbf60000000000000000000bb3760d8140341d00bd1ead17b22c5ae00cf4885133f6363800c7cd1dd07462f7700cdb80301325eaff00c7297ffa06514d900cbffc248222fc6a00c534b4230ea966200c9ebd61f61647a400c1e70ce9fa3b74900c73895f7f09e1f300bd8e1a37b99151400bf27c35842e451500b3938781f0900c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨815,94198,0xc15d769d7381fe9000000000000000000000000000000000000bdf5295752a54e7000000000000000000000000000000000000b7ee399e1f7b13a00c95aa9a79ed57cf00c50da26c9f0cbcf00c7cc9d719c9887500c3597588d05176400c70ae7aca279bdb00c165579c1e92e8500c5024583c24b01000bf19072b0b58d3400c1506f9e6af18be00b9a1ed694d812ca00b93a79a45e0d49f00afa285543797de5000000000000000000000000000000000000c16f4f85597bac6000000000000000000000000000000000000bf0bc1c01e1686b000000000000000000000000000000000000b91d1933683abd600cb8a0ed9898cad300c51926c073885f200cb05cb7c1280b0f00c368e4079fdb32600c92f65593cb062800c1774e6a803240900c7259504c5db42300bf2a8ccededf7de00c37e6ee1139092100b9ce3c9f913b36900bb657845d6e91b100b11094767ce6077⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨909,94459,0xc7d37e94c82d85200c15590f21f9f4a900c735b2e75b49a7300bfb6634bea7102a00c565438cc68908700bdc73157b94d25400c35530b0f45b31400bb615bac0b6b77900bfa9a5441294a6800b5e7e2965cd56b300b77a2949bc4157600ad1f6bbfa3c153a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨528,99892,0xbb226c8799ca08f00bb2b97ddccb872500bb319d87af6091000b766e22e8d40e0b00b79d5d394f8e71f00b7bc680ee254d6078aff05ba89fcec8500b1f5294c363450400b3496e861023ad900c38190043b2c2d400bf07041dcf66b3800c1e2e052fb23e4600bd3d857acbb865100c1072a172547cae00bb35b7dae8d60fd00bdda4da6027e83b00b7d01ad58eb22e100bb16fe022b5b40500b379b07273db9cc00b31f12c3b6790b100a9a43f581a754a9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨317,100798,0xb768f035791546f00b77326feeca437d0000000000000000000b3d8e6255dd895800b50d01bbf2ed7060000000000000000000ad7d06ad1aae2fa00af5acc8e64e05cc00bfdf84b06f526ff00bb41c078637ce6000bf2a2a910d1948300b9826264801c17a00bd45114423a548100b77a43be8ba73cd00bb2ade232449d7400b522aa2e525499800b77b5d6123fb9f000afe30067346d4b800af73d0afad62f3a00a5ffa529a4cca40⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨371,100877,0xb3cdf991ae209f9000000000000000000000000000000000000b14553bc879388a000000000000000000000000000000000000ab3e8da9fd2680a00bd2a99f2b28943e00b78d87b8c1fbc7000bb73ae06709df1a00b5de85fef59c99700b9973f09b22efb400b3d7b80757d130100b779701fd51b2c900b168bb0280611d800b3e07474e99628f00ad09667b99f9d0f00abc0da1323b7f1500a31a335a2f93a01⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨453,101142,0xb97958e7924e28b00b3f15af0e2e76b700b7d3f8d85a8dd1500b32a07d3fe4f43e00b5fcdb1eb570a8c00b1225cf973aad5200b3cd940ffb36c6e00ada6c7b99e0b9bf00b114867fcbce89600a903d6a9c013b0600a7f6d0569ca74b6009f14b4c2ad26ff3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,102362,0xad44ccaa084339400ad4f1303df3dce800ad55d28dec3d3e900a980b0c7c35130700a9bc796b39cca9f00a9de89cb07a693b78a1deef3bf3626e200a3f8043a50d413300a54c716fe4c029700b5dd942f6ef0c5e00b135c9915bc167200b523b9f6932ac1000af6ccab708e653700b335dbf34e63e2c00ad5a6b83eba28d300b10ebe15805628700a9f4276e0c5f25500ad2f1b82095482d00a57dab7f8d26e3900a524a0adfab386b009b92974570015f3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,103370,0xa98e9535de315a800a99a0377704489a0000000000000000000a5f49fde5b5341d00a71dac3b65435bd00000000000000000009f8b023ff68f9e600a160b69f306b2a600b3259d13d08ff5000ad788e8346e5abd00b163cb8ac8f2cdb00abb84ac1093c08700af78fc0bd8706a200a9a1f9281e2377300ad4f403c1f17dee00a73534f132dcc4500a997cf61d86bba600a1eaf8d1f24382300a18ade19dd30b3e0099032a7d8ff0cad⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨343,103534,0xa5f8e564b18faf1000000000000000000000000000000000000a35757d773cfadd0000000000000000000000000000000000009d4d7f39e31bb0c00af69ab48e61d91800a9cc64dcb96c07100adb65e484f7787a00a90da294c27448c00abd2c11dec3973e00a701dbb4b2e100500a9a367f4fa3a6de00a37d76e2208a7a500a702498c988c237009f10ec6a155336f009de2052bd354d2e00952573db7042c8a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨409,103730,0xabc445f34d576f000a71d48a9b18a10600ab116862c79d87b00a54d31facc771d900a92195f7583ebdb00a33bfcc03853fd400a5ffb5a40b9d1b6009fc01f5684b2f7400a32ba349c0e5428009b12f55f1ec9941009b14defa243b0fe00912c114eb9a036b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,104763,0x9f63245331d3a8a009f6e52ccf07b39e009f75aacae949b07009b9f89aaa544c64009bdee7b1a2db86f009d01816451815d178950a7e3e618ceb800971123e59489964009766416cda0885200a91c8382ce0806000a361fedd1c6eea600a753bfad98a46b600a1977537189b3c000a560ed600cf364f009f7aab9e5ec534900a32e58c8f6996b5009d0cf60efd80f01009f4f364ff211c4400979a58cc45316d2009750f1034fbce71008dc61072ef2e51b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,105497,0x9bb8a25843e16ff009bc51cc7cb7b4620000000000000000000991305b68861607009938d08afed1d40000000000000000000091c021a6cb6bdf1009386fa104e286e400a55dcaab9731bfa009faf2e7c9de5f2e00a39fa20bf55ef64009dee8f1b0f20da400a1b085211e52e8a009bcdcd11267e477009f7b00abb297e3f009951f519a8ee339009bc9f929d07e10d00950d3ffb133c27d0093cf9e4a38b7fba008b2aa3e0163c280⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨309,105401,0x991ae4da0c370bf000000000000000000000000000000000000957f29c0648f7e20000000000000000000000000000000000008f803671de38c0f00a1b160589bb8d30009d099a7f439572400a102358546a008b009b32081cabe4e27009f0ed5fc23ce256009920d7edc7476aa009be11363cf82e140095a8498d765632a0099271fa71a56ee600913362f037b5ec2009121cefe341f80c00875946d85c71a1f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105402,0x9f117ce601ee8ff00994cbc2cf0b517f009d45b2a7520caec00977f0b28f20e766009b54945ec01a3f2009567686a7f12ef000992a368739590890091fc36da78cca2f00955d6ad6d28e2ab008d3fa4bbb0b8f03008d51868d1ee0d3000834fa4ce4781942⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105991,0x918bec44b63078700919819423dc18400091a03961a44ab48008dcb3bbd8e1ae78008f08461ed94a6eb008f1bddc97452c250085958ff26a75d5300891d8e68d13b9f3008979d3971c3fe07009b4cce2e17eb815009593520383ae7c800998840128ed4a970093ca4db79e4113e009792c75172a2bf50091a59ae75ea15d20095555ec14c2cdc2008f282de3b12ea82009175b7f303ceb710089b45937352c3170087da5efa67dfd1f007b83d9e84febb8c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106585,0x8dc29f38b128b58008dd030ccbc8570900000000000000000008b09bdf796be36c008b32dec52f24591000000000000000000081644d40943843300852ab53ca96f01100977a93e48cf6b500091c929554179ca40095bbe93d17a044a0091029157c2a73db0093c69a78a7d913f008dd98040d8124bb0091850b616ccb088008b4dd38e91b1957008dbb6eff569f4930085c9a7b1383ad6b008119346cac72a780073ea51eeae10102⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106837,0x8b00d7a91a96ec00000000000000000000000000000000000008736ffed7d27b990000000000000000000000000000000000007d6640a868dc5ed0093aa4bb4c888e05008f011e4789953160091f24dbb9ab4e2e008d21d784d4729f1008ffb83d0f38f69d008b06e81dc37fb40008dac1ae7c07b0ce008761bbcd212249e0089ce845c854e8de00815d5342919efea0077d90062584cf7f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107743,0x8fd7fe443d1801c008b1bacc5dcfe4d7008f107e46dd2b63d00893ad18484db09d008d0e9505e2d3423008712c50a646d3110089ae857f3644401008345e06307acd55008587bb7459166f60079a05acd94851630000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110247,0x81cc0631a275c460081e56eb53a311d10081f3d195b9c0aff007d4c811b9e59d02007dbb88ef42d7c4d007df2328477255390071013b8d4da89a800753a8e8e53d43040075ae9eb55696dd2008bf1e43931f6c75008728587415df28d008b16a891b83829600853c6d9f5d315c5008904d22665c9dc60081fd9f05c2d848200857190fcfccf558007f0a5d7e954c0ca007fd94e7a6a3bba30075f33c57a196c980000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113632,0x7d9438114dd7b99007da9dea8972d8f60000000000000000000790a4358f0c9a96007970a0ff444a57300000000000000000006b83845c8c711af0071445c78015944c0087e1a5224efc21900831af9e5d271ce50087048e6487ea9da008122afa16c5f97b0083d21b6470910b2007db838172856c3400813c71f0fdca43a0079afa7bd69f4ca6007bb4e035ffcef7700730165ec2a1a0460000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116340,0x796086c43621f3200000000000000000000000000000000000073f793cc647136e000000000000000000000000000000000000678f987036fc2540083b2386fba2bcc4007df902c48ff2d6d0081ca54e390a66de007bf8f24b2c27433007f8e1f8a12f256900797051653eef3ec007d084355653da3d0075540160f246a7900778258ffe9b1f11006d83c4312e0d3930000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118328,0x7f74e2c68a9b4330079ae72b1d0d49eb007d826113a5de8f00077a5842f846a94c007b47245deb4ad6c0075285e118b0c0a40077a1eaa99c04e3e006fdab8d2e2fa11f00732390e24f371d80063ddb50b27467100000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 672375573851654926191240491056632970251973201086042172585480663

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

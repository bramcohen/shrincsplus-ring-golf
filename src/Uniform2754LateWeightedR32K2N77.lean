import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N77

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,77,32⟩
def factors := Factors.ofNum 4545 6618 4912

private def p32 : Recipe := ⟨0,65537,0xd103cf90aafbc1b00cf9fb2811192cf700d303cf90aafbc1b00d19fb2811192cf700d503cf90aafbc1b00d39fb2811192cf700d703cf90aafbc1b00d59fb2811192cf700d903cf90aafbc1b00d79fb2811192cf700db03cf90aafbc1b00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨89,65538,0xd7548e941a5114700d75579efcded3ac00d7561483660f47100d79339b74a3ce8700d79a92bee67e3d700d79ec287e14552600d73e5599e957bcc00d7799b7fd9ae8d600d799c726592a98f00d9ac7bb007fad2f00d59e6636c57912a00db171f9fd9301aa00d70d5e8b509f61900db666161c789fad00d7567dd342c4ec000dbc0849801db1cd00d7a16aa5ac28ffe00dd0703e6beeadb800d7ad776fb63a9ab00dbcbad713497bb700d3138d401bec21000d7521b89d8553f100d75306e58bf165700d753a179241371a00d790204ad05d7f900d79779526c9ed4a00d79ba91b6765e9900d73a92e41e39b7f00d775d8ca0e9088700d79604708e0c94300d77a0eb7790763900d59b875308005a400d7ecc8cc45ad0d600d70b7aef87f861900d93c7e65452e52d00d7540ac900c916900d98c120104cb21900d79e5139324997100d9cdc8a7d6f0bbb00d7a9b4b9eb1c95d00d9793465978aaad00d302b1171ecd0f4⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨136,65538,0xd78e8777dd2471700d79095f00140d590000000000000000000d74d8556886d2cd00d756d3f2e7f80140000000000000000000d3f7af12c59849100d548b836a6cdabe00dbaeb556d36b85600d78877544d5b68a00dbc6376603d394b00d79a98e6480501000dbca6167f38206600d791fd9a59f870700dbaba69855797ef00d75ccd1a3e8f19500db44f1642bf829900d57e759accf250700d777cadacebbbcb00d1047edf1a22d460000000000000000000d7870d4dba9a6da00d7891825da883c60000000000000000000d744872aa7fa43200d74dc5e00b05d870000000000000000000d3c9c49e05c3ad800d5312eb84c5fbac00d980e1db913170300d782a3cde3cdf4100d9968e8d5d3a2c700d7940a8f25eb25700d99b0233c3328bd00d78a7d57f2e9b6300d9806900e50804f00d753b4f0145129d00d923a4e753b68a900d566915f1292eca00d543ef37eef67f800cf372a0594c9ab4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨110,70203,0xd713e0c08fc3af7000000000000000000000000000000000000d574b1789a71133000000000000000000000000000000000000d30c934cc94a56b00dbb2a492e3051ad00d77afe875396df200db8d81bb9c00b0f00d7557c3d552eca100db53c3e309bc29a00d715a6e0acbf71500db0560b680389ff00d58084952be56b700d93d58de6ce233100d34faea7cc7c41f00d53ed280089431f00cd2ef4fcec4de59000000000000000000000000000000000000d7059e6bd59dfd7000000000000000000000000000000000000d555946eb0e83c3000000000000000000000000000000000000d1a1977397fc7c100d987d789ed29db300d76edef5461b43300d9676759167bed100d7485c919fb9bf000d933f896124000e00d7075ca5b66a12b00d7db6586747141400d5612746a33328600d720562a927512000d311697be27e0fa00d31414e5d9a9d6c00cb78415bf5d8ee4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨222,76888,0xd9048ed02bace8b00d5c572e440c96fd00d7b614d50ed87d000d56ead99d46d04600d753c74e15f10f600d502b2d398e432900d5d5cc522b8c85e00d329c531a2f585000d3f0ea1028f635400cf6fba1aa34d71100cf63e968d60740500c7d1cef66d7f4c1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨473,81669,0xd1a0197e5b208ff00d1a940fff93b43600d1af4425d755ace00cf74466504b4e4000cf9e61ad24d0e8e00cfb65f90638f47900c9617fc5784121b00cb827b601ed8f5700cbf4507dffdc6cf00d90f1981c0eb0a600d3be7e14ba991bc00d7a391945c5884400d3510eb8360b21e00d7252a0adbfff0800d1b35cc24cf3ca400d560d6845f4da5f00cfc598fc56d967400d33093491c7811500cd1cfd8c9000bcc00cd1e678eb86fd9d00c3d5c001de49d4d00d19e4044ce59e5a00d1a767c66c7499300d1ad6aec4a8f02b00cf721c9f95336a000cf9c37e7b54f6ed00cfb435caf40dcd900c95a61dbf76706300cb7eec6b5e6be7c00cbf0c1893f6f5f400d5ee08baee75d2c00d3bcbdcf3babde000d5800117b4c060c00d34fb8a4aa111da00d50d387186fa9c600d1b18388c02d20000d345dbf1bc78f0900cfc36f36e757ed400d11b2954de6e68e00cd1b36122fca35d00c9f4db64cec189600c3cbd5e5e7df2cd⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨517,84877,0xcf488a5aa4c4b7600cf4f1903ff618cf0000000000000000000cd2455a537cb6a900cd414d29041cdf50000000000000000000c73dccf0301e86d00c91cabcabb67ac000d5d35816d63fb6900d17b31c3f85109a00d55bff2fe438e1d00d1131a16c9c6c6d00d3d2ef30b15c55a00cf53a44cdda1af800d30f681deb91df100cd54744d7e649b900cfca3b55094cf2f00c98150e47cfe57c00c951c6a6c114c1f00c131778195becf40000000000000000000cf44fd3e7ac86da00cf4b866f17b6d740000000000000000000cd1fb40ec79356500cd3c955fe0515fd0000000000000000000c72b80c52baf7c500c912f969b5b840300d3aaf8c9cd2cadb00d177ff900d9f64200d33f66becb0036b00d1109e3fc817d2100d1add8855aba29600cf500dfda5376c200cff61e33e77a64800cd4fae6e50b8c9200cda9d5793b0572700c97748a6df72d5d00c72e98af2f78ed100c1011b9b72a424b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨530,86797,0xcbf2d3cfcc6c6f4000000000000000000000000000000000000c9be97e56b2dca2000000000000000000000000000000000000c5223ac1647400800d3733a1e2dbf24300cf2aa951327028600d30e54b0f9bcb5200cda75088d582c1c00d1613d30a8e200200cbfa9bbba397c5800cf8d032b44a9e6d00c9e24317ad9ce2900cd3be916671d66500c5ce167fdf8846300c5baf4cec05db6400bd65f707652186a000000000000000000000000000000000000cbe869c8899588a000000000000000000000000000000000000c9b0ca9ba5d17c1000000000000000000000000000000000000c507963cc32fced00d153ac0c462845300cf262dc0b8d887100cff10fc7eabfa2200cda031792500e2800cf45c05d20b974c00cbf0213547cc94c00cd7002b02ede9f700c9d4298d707b84400cb266901f5e32cc00c5b11a2fa03359a00c38f2d3918d160d00bd21eec598b4650⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨408,88471,0xcdfee9e5d49f09000cbb24b73694c0fe00cd6e723b0985de700cb2bb3072fb9eeb00cbd2c36ed279a3000c956fa29980050400c9f87b5bd07cd4500c72b3148844447800c773d216c23a11100c1be897ae1740f000c102372a9a900d700b93c0d36dc18792⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨367,90422,0xc5a3ecd8e4bd9cc00c5b00fd1d4448c500c5b80863e7ae41600c324555cc46ced800c34ea420ecbf35900c366bf59f8ebfb900bba2fb41ef9e4c800bdcbf365316802500bf2b16f8a37c6b100cd7f2f45c682da300c92f2926d3b987200cd09a70c1e6a41700c7965f44f3b0c2100cb431543642410600c5bd769e0a30cde00c945b629bc8154400c3760b635fc222000c5ac2823a04c6b500bf556366e5bdda000bf05d7b8b40abb600b5d13f37dd960d100c5afde821cec41a00c5bc017b0c7331300c5c3fa0d1fdce6400c32fbf21d5456c100c35a0de5fd97b4300c372291f09c47a298bbe7eafdeda78b400bde60c1e91694e000bf382355537d10f00cfa55a7b39c8e3100c9368f7f8f00d1000cf241d2fd371d7200c7a063eb985895f00cd6343e19a9da8100c5c96847425f72c00cb6627cee4c836100c3817528709aa0800c7d6ce232cc407f00bf626fc395be7fe00c11fecb599f9cd100b7002b5be376782⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨718,91826,0xc31294a76e8c7da00c319c044251137e0000000000000000000bf94ac3e41cf30200bfc854ecea478100000000000000000000b984bb358308b0e00bb5850ed0fca29400c9fbfc6b871c78e00c58f65cfcb701e800c95b48ece453a9f00c5080c0df8fbeae00c7a225149a1bf3300c31ebcdf8e0f18200c5a9b3b635626c800bfeaa9c44ccf93000c32e11be049342600bbd1a60db52a1af00bb7ba3e1983886600b33af96e7fe7f600000000000000000000c323c5022954ef400c32b13f985a71500000000000000000000bfb7cd649a06c5d00bfec60509e795320000000000000000000b9e8fbd3984190800bb8bd128314885700cd174b081e88e7700c5a3e36ad49fae600cb7de0b07d11ff600c516417ed4467cc00c9cbcbc62775bc000c33028ab13ed82900c7d41b1cdbb3ba400c107a4e5ef721a600c54c28827207ed900bd03cdfc821c87100bda174b490e227b00b39e047a2699254⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨771,92093,0xbf6fb4f50458acf000000000000000000000000000000000000bd247ab86f7f425000000000000000000000000000000000000b7627592669e01c00c74a98faa3c25f400c3039cfd99e0f0700c5c3897d6a71e5400c15758be54dcf3500c510b42d50192ab00bf76e197d67244900c31848aa8993c6900bd41512ebd7bd2600bf92e63eb4b5bfe00b918246c378888600b7f7ae9444656a100af7f9e6927030db000000000000000000000000000000000000bf96ad481309541000000000000000000000000000000000000bd4e0d707e0f931000000000000000000000000000000000000b7d628d94c0b9c400c96b87379b123ba00c31992e7b98a14900c7f083af688c3d900c1768ecbf0c57e900c72bde1fd393ac900bf9e2d49e8787a200c53433e78647fef00bd6c1cbe437616500c1bb082df3b5da500b9577e18bcbdcc800bb14ed3c049ac2200b114210fa01087f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨819,92075,0xc5d97ca34eb836300bf7d4c024bc3f3200c54342a9a7ede9800bdfd291d3ebfab700c3856a9ad65c10b00bd1a26c1c49642a00c18b69b4789555d00b9e7e147c604fec00bf10da621fb152100b5a69384a96c39e00b74fecf1624f9af00ad52993786c3fee⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨518,100371,0xb9d540898351ffe00b9e2e48d7e19ab100b9ebda0235f166000b739e80dcea2f0400b76460cd8b675cc00b77c93f26a9ec8f00afffba0f8318f1200b1f3f039e0b005b00b3428b6ded83d3900c3320c5bff9349200bd999e50b25925b00c17fb28eabe9b1100bbf12281e71d86800bfa89c4c12467e100b9f1f4865953e4e00bd8d6439a02ab0d00b78bef29c70dac100bb000ac1614d52b00b36ef6202a7559500b34726734f2662e00ab07a7487f07d7a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨332,100103,0xb73d667819fd07900b7456d888823b230000000000000000000b3c319aec06ab7400b3f899209a0bac80000000000000000000adb27497586d10800af7351dafe2e25e00bf94c77230d62a100bb0bca96a8333b500bdfd36b409a74b100b9468ce885f0daa00bd1c53ea3847b4f00b74b02e035ad82800bb106b292d6adda00b50e0d1e3ea980300b77549f8abfe0b400aff4538d30ba80500afd2dc70ae9485900a75830c778e40b8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨386,99799,0xb3b8b3b6d88f2b3000000000000000000000000000000000000b14cedd212867b0000000000000000000000000000000000000ab841a385cd9e4900bd10f752ca6afcb00b766ba57ccb303700bb58c31eca7218000b5b79ef780b489500b9837a551555e9f00b3c0e43a5f42bde00b7755eadd812cf800b16b9b99a362a5200b3fc7ed68cf870800ad2d7482a48a5c700ad34b152ca89e1300a3a06f6c2a750c6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨451,100039,0xb9771852eaf8a5600b3e7e3ff361184a00b7d7f145577e6a500b32985a4a8affad00b706ff54353494300b12c03b929ab52f00b3eff313000855800add0f96372797eb00b13f88774d5adb800a94e327c57dd62200a97b68d1b4c7a90009fce7f2f2b0ca36⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨335,101248,0xad6f53e20d3871200ad79f1a9fcc814400ad80ea9ff56c96500a9d6d249b29db1000ab0c492ca37d84200ab1f0483813054c00a35f064451bc84b00a55ef474f738e6c00a5c668742a8063200b701d8d153cced800b14a2390a45d39e00b53fac7305acd3b00af8bd68cbc9569500b35c7c67a59681400ad85aab4e9e87d500b13dccfb8466f3600ab2ae776cd42fb800ad84b2f88edf88a00a702dc70acee9ef00a5cfbd22b6819dc009d62d8f017e1687⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,102219,0xa9ea8e67f62460500a9f719c82e324a00000000000000000000a74daea37380e5500a7767c3fad9773a0000000000000000000a134ae6342fcb9b00a307cf03fb6fd7500b359146998ace0100adb48e21ddbbc6a00b1a87983ca6987100ad03f4d164a92fa00afcdb65846ceb0f00a9ffd32fbd9a77600adabe6af2974ae000a7919518116328d00ab18915f692b2c000a3633fe56b4ae0d00a3534e0779e077e0099e470cd8e12e40⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,102390,0xa750adcde09aa8e000000000000000000000000000000000000a3eacba4e8cbf4f0000000000000000000000000000000000009f17f7499e7558100afcf06bf923163600ab228ae8d686d1200af1cc20ed4aedca00a95a74112be664f00ad36ea1fe6af34d00a75708eb84c0f5400ab223f64826c21e00a50c8864ac53d1900a77e3668356a1d0009fb092203925d33009fcbd7a607d308d00972aa8cb239ef7e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨426,102668,0xad3ae9fc67fd89600a78758638be381b00ab81fbdc60bc05200a5d0c6e2fc3dcba00a9a2b08b2dd47f600a3c7cd07f9b3b8500a7802682c01a35000a1579db4ac21af800a3e2e7b87c3d465009be6b3d76e983ec009d1eb7b13f2348b009352e57608cd3b2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,103740,0xa117367172443f500a11f46f46cb7fc000a12492ddf216cd3009d5f357a89aa9ff009d8fcc604923a63009dab7be3e313190009707771505b39940099031aeb9ff62b700994e6faed403efc00a9adde818b32cde00a507420d2859ae400a9041dc34cc7b1800a3341aab2a5659200a714d8afef1ceee00a1282ea4100eadf00a3edaaa2f25ca86009dbd0d5f59ce39100a128ae620a8ef8c00997c8a1e3a7c85b009966381ef95f001009108610ecaa710e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,104522,0x9d76d2f59c85795009d805b7b2fe2216000000000000000000099f6311f3d6b5c2009b19617198029a2000000000000000000093d3fc96830354200958a4514626d94300a71efde330e768f00a15bcf38bec565200a5596260eeba11e009f9555970c6b42900a36fd9a2d4aed41009d86fcc4790d88800a14e6264603a460009b2d7d143cb6be2009dafe2ce28731af0097080dccd67bcc0009708a33b54399d5008d6d0e0157aa18a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,104523,0x9b0318f4430ecd900000000000000000000000000000000000097748629e25934c00000000000000000000000000000000000091ab7031e08c7ce00a381e7b1b45eb86009dd0782635339cd00a1d12f5bb8107fc009d0f798ac526d70009ff24ae56b27088009b07f192c9c7994009dc928daa54735a0097970a7fb4190cc009b2909965c790430093463132345b5c700936a384524aa4ea0089c8862bbfcc1c8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104681,0xa107b4efc2a5df2009b3a99b55694d55009f3d282f52f331200996ebf63eed53ff009d51fc421cc442e009761babeab6ccf3009b3145d115054130095074c9490d672400977bb6898a74bfe008f75ca7ddf764e0008fc8e77b29c7d460085e7d769e839ed8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105350,0x93b9966b036d8720093c5922979e34860093cd916b8dd6966009118614b565506c00913c4a7cb0b4ffd0091509796c42d8910089a5a88f4f6f849008baa314a3c5282f008d0b0bf1fc592e0009d64fb9ce236c020097a8cdd3b784419009ba9ad0abd399c60095ea068d802f7f50099bf87406a2ff9c0093d2dd2db75951000978b3ed410024fa00915d59b6fb21da60093db3e25e8b268c008d2d43b2efeea7e008d161275fa4969800837c0aa20082587⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105558,0x912bab3a7b2a5d9009132ed309214bd400000000000000000008d969b09046b94e008dc4759ff99768f0000000000000000000877ff27ef2df673008947b7aaa2113990099d7a159145254a00951862a3d5a87a00099193f2edfa61770093440303e13b80e009729c86a269ba66009137e480f26bb1400950de01939cd41f008de26cf998b71f100915e25cbf9ffe380089ad02052bc795000899a0a55c76ddfb00810c6bf286a033a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104985,0x8d8ed5bfd2ef3c90000000000000000000000000000000000008b1ca9365b0f2ad000000000000000000000000000000000000851ce49b8f083ee00972f52ab19e24b2009168dbe5e96e9c100956b7ee261cef2b008fa37840acfa46100938380d1987a71e008d9630d1642b169009161ae036ae29c2008b372082461d1b4008dc661326e732900085dd6ac936ec36400858442990f04c320079651d6aa90d61a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105003,0x9377add061e2ed4008dbe61acd2c940b0091c0eb88e17537b008d0249fc77ba392008fd9513d4295ead0089ea54c6d51c818008da299cf5a8289e00875dbf3c2cda10f0089e5ee6c238b40200816c992e3d39962007f0bf3e7f36cd79007321ffead7e1730⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106464,0x85f3416d03cba68008704f691165a3a100870b619b15954520081f86451b9d9cb4008337c719008a8ec0083551c67b12e77f0077ec55a4ea28204007d18aeba9d42f58007d7e516a2ac3b32008fc50ff50641f75008b0b9c68923b856008f093aa3c4fa4a800892decce780b398008d0cb80bcd8413a00870fc123a7946b00089b9648de3220af008367a46c76eadad0085b46bb789edfb4007dba677eb0ae617007720a0f2a76bac300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108602,0x830eccb26aff6970083199e0f68657ff00000000000000000007f137ddbe2b0222007f509788338739d00000000000000000007372d8e5a5690320079216e5a07ca7b9008d00cf2e2e5d73700872ce0ec89691f8008b26421cec8715900854b832b3c37250008922a0af4d98b5c008320cf048d4cd970085d5ffeeafc3ad0007f764f6a97bca650081e82b68e6142af0079c90d6b9d2b6620000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110034,0x7f2496183d347210000000000000000000000000000000000007b3c6fb7defd80b0000000000000000000000000000000000006f7e67f659a73a50089169488af0922c00834497b8e3cb2dd00873b005eb46411e008160b463231da8800853293fc1e81c5a007f2db35f4f6d18d0081e8b64b6fa092f007b773fbf376d1ae007df1ee57077f1b200755a0218aeca4a90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111295,0x8524ed5968df0b8007f53aad7ab1fb9f0083469dd44e31beb007d6b027a1302c1100813646f0ff96b80007b2b93c53cc6bc1007dd5d80c790d990007748b77d9ad8e3e00799ba1e9d9c0b22006bc92860205b78f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 240563249064805077814786686223220560208678479478165132416341849

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N77
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

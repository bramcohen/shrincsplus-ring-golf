import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,30⟩
def factors := Factors.ofNum 5476 10506 6188

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨688,65538,0xd5bee7174de7f77000000000000000000000000000000000000d72254699f45010000000000000000000000000000000000000d74e58ae3635ed300d9040881e47ad1700d3f98a0645abadb00d95b14182df22ea00d551833e59d80bf00d9ce8cdad01abb100d5bf68cd2b1e1aa00db32fe554180a4b00d723f74134e2d5100db8e11a40ac885900d75a78af624f7d500db9a2134d0ff9e600cf97692c6e96105000000000000000000000000000000000000d91c936fa317284000000000000000000000000000000000000d97194201383048000000000000000000000000000000000000d9a8f8dc9de407200d76bd53434a703d00d74219585c717e600d7e59561a08081800d7adf96c88f916c00d9436c4af0d564900d91ce69c693867300d9acb5735e14c2f00d973ad472e93fd900db14026cdc5ff3d00d9b885a81ec28fd00db08668770d503c00d1b625a4f797437⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨971,65538,0xd986db7136a6e3800d94383eda8a2dd800d9a74fd22af39d300d95b4a242e2272000d9b6d937a8267ff00d95ce588607600d00d9a1e76daac0b3200d932d97af7b0da200d93412becbdf8be00d724eafe106536d00d31578e9734876e00cd9d290a94222ec⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨453,69837,0xd79e635cd6af0fb00d7a48fa90c3b6cb00d7a89d8dfea450700d5ccee9570a734f00d5f85288b6bb26700d70885d8a61b28200cf20eea93cb187400d1de98b59f462da00d349f91bf6b078c00dd5ae8945179a1400d92e838502e7a9100dd3bb4fe661cb6500d90e856fbc41f2a00dd088f74caa11d000d7ab60aa4532b8c00db81aa2b261128d00d7105df98d20f4a00d99230caf246e8600d381778217ffef600d1b2e54b8810f6f00c7fb547862795b200d79f8d9bd5244f800d7a5b9e80ab0ac900d7a9c7ccfd1990400d5cea46e79af09f00d5fa0861bfc2fb600d70960c52a9f12a38cf2b5f982b22e7600d1e22cfaf861ff300d34bc33ea33e61900dbf070bffcbc3e100d92f3f3aacb1f3500dbc552bb899eec400d90f33fe173d0a500db7d2a65058c5e200d7ac8ae943a7f8900db173c237f2420200d71138e611a4df200d9248eb37a172c200d38341a4c48dd8200d127d01adb3069000c905e13a3ac1bc6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨654,77746,0xd56ce53130918ec00d572dd35c54f1480000000000000000000d35c9188db5762800d37d847476142300000000000000000000cb92fda536ac25d00cf17ffca986730500db9e32c6a39954000d75b904f13f71bc00db5075dedd628e800d713bda1e07bb3a00d9ee759765a690500d576fb78a7d0a6000d93777b1276341400d393387f8a82e1200d71114292699afd00cfab6a53a03943a00cd5e38e1505598e00c50b91a68b215180000000000000000000d56f1f97bace93900d5751b0f1dc45580000000000000000000d35f41c80ef4aa300d3804640c759aa60000000000000000000cba2f9900ca4ae200cf1c07279cd112f00db2a8d5aab92d7300d75d61baa59f26300d9e726d10ff044800d715411f139220300d967338a43f905600d5793bab7358b4700d7c6f70f4b1398b00d396056f075abc900d590fa69aeb145000cfafc80d7a8758800cd0095f81f10c0900c50b23765aa53d4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨694,83291,0xd30fa043f98e399000000000000000000000000000000000000cfda3be83656467000000000000000000000000000000000000c93d778b0d8a72600d9760636cd073bf00d531c420344357200d91a7edb7c6e1de00d3c11a95d5ce38100d77c5a5e72aa91500d313af9e761333a00d5aebdb01d98a1a00d101cfacdf7113000d3420d636b7738e00cb7bf878e0f209100c979d9f5c9ee56500bfcdf9a08764d2b000000000000000000000000000000000000d3124b48166112e000000000000000000000000000000000000cfdfe11b1dc8647000000000000000000000000000000000000c9491472aabb39200d90ee41cb9e711600d53459f834cb81e00d79b3fe4e7c67cd00d3c51a040f6bbde00d715e91d687b0a300d3165fd0334e29600d53cbd176ee9a1a00d104ba14f3de42b00d1dd5479c90015400cb8291398dc012700c91918f233e43ed00bfd593df867fd5e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨768,87604,0xd59ac2bb605738900d1ca66d064fa2c100d5272d5e94d21e700d13d03b2ffca5bc00d373008aebb1ff400cf63fbd7ab96d8d00d17e25957b15e3600cd1e7f61dfa46f800cddf81cad207ad300c5f56220252040200c502382911962d200bb3592c757acc82⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨651,91599,0xcb73d1f648a173400cb806ac23a202f500cb88b0b680ebf5b00c7a19ce88496ffb00c7f2a354103669500c9106709c630f0a00bf289977da0c69b00c1a8f42e97cf23700c322148e23bfef100d37946d496f6a8f00cf28f83c9f5153200d3002f0fbbc356d00cd839f8812782f900d12a44ea235a70800cb8e53a9320a98a00cf120b44e399b3100c91f0cea3e8517000cb1343ab4fb0c6200c35192ff269e5e500c1199e5502cdcfe00b788f89c8aaa24000cb76f471fad156000cb838d3dec5012100cb8bd332331bd8700c7a71487e13baf300c7f81af36cdb18c00c91322d9748348638bf41cd4645fc74f00c1b13cea3d0eb1000c32638ebf65fb5e00d37e54657cd534100cf2af53323e5aaf00d3055cb6e26cf7400cd8651b426e5e8800d1321bfbad1437900cb917624e43a7b600cf1cc409128dcce00c921c8b9ecd76ed00cb283ee9821a20600c355b75cf93e25200c12a31ff0d3c00500b7935da43f0b306⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨678,94892,0xc78e59a59315a2a00c79bc109f67a5ce0000000000000000000c3c347e1f457bb400c50d67c97c6c3860000000000000000000bbb17818706696000bf0533b5b99446e00cfb8a38801b35a700cb55d0f7a710d9f00cf20857a476659f00c9ad342abeb958200cd42cf8aa11e1f600c7a518d48b1b43500cb220993293b20100c52aa96f98fd10500c73f7f742ebb56500bf84d05a057ee5700bd4c58554867e9c00b3c7c9a9c128c060000000000000000000c79561d80df6db500c7a2dbcb20ca50d0000000000000000000c3ceb2eaaeb1ccd00c513556886b19030000000000000000000bbe15535f14eb1600bf0f9cde5e63a8c00cfbfa93af83e1a700cb5ab3c78f8e72900cf272c2e129234f00c9b3ac6c549297400cd4c091be7a153a00c7ac403a519881100cb2d584564d663400c530baa8ad4f97300c752d5fde93c5a700bf90016624fbf1b00bd5e7178b76ba3d00b3dc1f915c1b6df⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨705,96625,0xc3afb405ce9d7a0000000000000000000000000000000000000c10b9571e9a563d000000000000000000000000000000000000b952e487fc3db6400cbe1bc17283136f00c772dcc252aca1500cb362f8b3eea41b00c5ca0f1a6a7d91c00c9562ee02da435e00c3bb4dc3c475e8300c732da02c4ee9f700c1367bdf2d29d0000c35cd7fadb0297b00bb6a507bf87efd400b96e6c2b8d081e400afaa1e397db15b2000000000000000000000000000000000000c3c3d5f3ff159de000000000000000000000000000000000000c11caad6b8728e1000000000000000000000000000000000000b996fe8300664c500cfad56ca036a1c800c7811020246a6c100cf1472cf71ca77300c5dc851527c2ab100cd30f736fbad61800c3cf936dc51705a00cb117a1c87d34b500c14803e5cfcff9200c736e6dd2a4087800bb8cddbd908b91b00bd469197b06944400affdcf310544a78⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1691,97420,0xcbc84cf351cfc9700c3a2e9917984c4500cb235afe18e901c00c3019a3c8df621000c93de5b8a53f31d00bff0995ab104ef900c7174c51187d0ad00bd5116e2aecefa400c32be4983ecf52800b749e1b41ba90ce00b92c0a61e852de400abd4470e9365e78⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨997,120742,0xbdf1db772ad1e9c00bf036d1bf4d00a000bf0a5219e7eb22b00b9b0903a3879f7b00bb02e13c6aac2cb00bb1b26d36eb0e5238b125de85938c44700b378d32bbc28a9c00b500ac64419b07700c93d211bbba02a700c36edbf7df0c30000c7468b8a52213cd00c16856ce184828500c51b2f1d4dc107b00bf0f0494132958e00c187d0cee32f3cd00bb2a8dbf4beaf3000bd3df4c159b12b800b52a731e5365be000b32993d4a21f33600a915c4b84229f9f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨292,117593,0xb9ebf88f6b25e3d00b9ff7e4623eace80000000000000000000b5caeedd6bc94e600b71338db56f23e40000000000000000000ad7cf6a33b4bfed00afc0f3a3956931d00c5233508f4f8ee300bf4ce619da4b43700c333b5ea2a76e2200bd501fae683956500c113f41d21a377400bb069299116865500bd92e10aa685f3800b731d16edf8226b00b9732880c81582f00b15102b2e579f9600af3045b0c28581e00a52a6b922a60c90⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨325,115685,0xb700d93dce8a08e000000000000000000000000000000000000b30b925565c00c3000000000000000000000000000000000000ab186632a3ba86c00c117472303463ee00bb3f50af9f4f69e00bf2c7dc37673edf00b94918d2b881afe00bd1451967fe92ba00b7089a040907ce700b9a02f4d115fe3900b338187107a369c00b590299e4ea557c00ad2ff75896fdaaa00ab421a47b27704800a10c071d834de98⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨359,114732,0xbd17dfcbc07484e00b73ea932f6c991100bb2f71fbe65bcc900b54af7f1babad3400b9189a2b47609ee00b30aa623d7d67cd00b5a25ca5719ed2100af2985e46bb630600b17b12b5e4ed7d000a79c3b2cce72f5400a725955d3e65ec5009b6ceaee8045564⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨321,115349,0xade05bf4ebc34ea00adf33b0346d960d00adff9fe9895419200a9a42504008eefc00a9f849ad37728bc00ab141da02d75140389fcda38325d520c00a3556cd3158ce4000a3d508bf3f23a1500b91da342847a64800b341b6f5e549b0900b732dc4a3ac5ce900b14a0363d23fbb200b5160df21476a8a00af0408cb2fdaf2b00b18c816d7f1268500ab2353cf97c5c2b00ad3c71691102df000a51190e4cd4b6ea00a1e691452d4b6940097de830e499f56d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨264,116242,0xa9e2913e23dad2300a9f4dff434b5cf80000000000000000000a5b802de34230cf00a708e980aa756c400000000000000000009d4ebaa217a7cc8009f9aa83869e471d00b51ecf95755799500af3f83a195b380f00b3322605324672200ad45f62f563318800b115179ea5647bb00ab00d4f17371e5000ad937685e4d277100a726f3367be3b0200a968f4d6506945a00a1357fa24deeb72009f1e03045cc9ac30095110dc169eb646⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨288,116395,0xa5f7fec14361cc0000000000000000000000000000000000000a1fde20799ec30900000000000000000000000000000000000099fd179a7605c3d00b1206ce0bbdb86b00ab3f1df9eb7a23900af340e657e3e11800a94650ae306bc0600ad189218ec5219900a7036f6a9b03c7d00a99f40a765b4a5d00a32a5fdb84ce19000a5838512bafc766009d184c6ffad859a009b37790e5e1e991008ff3824f2cd5714⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨313,116463,0xad25d6f40911c9200a742cfdd13bb6a900ab3996a5d0e12c600a549d1c0c77c70f00a91ce091ee8e43800a304accc87ae48b00a59f868983cccb3009f1b3400d36342300a16ee0a0bcefe7900977c7a504bb1a5400971ffaf99de1f18008b587210de8e659⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨257,117484,0x9dd4685fa977770009de6db31ef0d610009df2f90251020f700999109973a05a640099e1217e241b7e4009b07622b0e47ff4388fc287a94d04337009341433ee8e3efd0093b70ad257c95b500a92c98392e76b5600a346955f1d0cf0c00a73cf21aa8875ee00a148a7eb7f1469800a519867f71a7d2e009dfb3a410fe6d6b00a188d95c5d485f2009b15dceccd5322f009d32a557ff0ab8d0093ff1fd648d793c0091e83f1687c8c1a0087d7a1576084236⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨205,118425,0x99d68302126253d0099e861ad23e6180000000000000000000095a5dd02e1c0e8f0095fb716789540dd00000000000000000388d4cfa176a23184008f88a58916135a900a52cc8252a35288009f43ad1544aca4400a33b2255f01f123009d440b083b76de600a117d5a5b7059710099f4dd7643cab11009d8fbc2c6bc638200971a578fe0ac99800995f7b188c7511f0091250c38d87c993008f24116080bc9430085110820c1e03b4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨234,118457,0x95ec53c6fc9493900000000000000000000000000000000000091ebd30410894e300000000000000000000000000000000000089fe0b434a93f0f00a12d4772d1bfcea009b42968dadb9a8e009f3c3eae6221f8b0099442edad0dc475009d1b1ec9522b83f0095fad6b9428fb2f00999c4f58b5029e100931f5d23ac34bfb00957c2957f15a6cf008d0ec9ab62b684c008b4022dfdd93599007ffacf974b47b48⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118342,0x9d321f5ca27cbcc0097461526cd0b603009b41a07ac9e3e360095480dc45d85e4600991fe08a4fb30cb0091ff5bd1cbeda0e00959ea15a7106ce9008f13702019aff9b00916c3b7442c97f600877e42e52f4c029008720b7d73277ef2007b62214c47b59b9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118926,0x8dc8fe4bad3c52b008dda51170c8b0ae008de5e0a61d1bbac0089880d5dbfc12bf0089d32f6ac3731e50089fda8d2ce0d39e007f472b68d16e3b400832e093594db02500839c61c121bcd9400993261c2829e52d0093452839e2adb2800973ec354fa11fe4009142de3dbd92b0b009517d87fadc7ba0008ded888fbad02e100918289589c7c3be008b0c2d1d887992d008d2c7cc90b72a130083e25e43ab4dba700810a1bc5c6f0052007168283f08190bc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119503,0x89b81f090c902c40089c90c8a31064cb0000000000000000000857edb17b36d93f0085cff41bcfd78eb000000000000000000079f5513f2d753cb007f2e18d562a35960095251666df62dea008f35fd0aace002b00932fab85ff5c4cf008d32cfdb08f3ba700910aa04dd80b8a10089d4b89d2931f7e008d7746889eb6639008702a97af9ed3c100893f046ed71807b007fe5091fc4bed2c007737753fe1f0a360067f15508e73cc02⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119485,0x85b3062d4239ebe0000000000000000000000000000000000008195f58d93db15300000000000000000000000000000000000075ee292517cf9ba00911721b3ad5e785008b273c66a1552a1008f2181a79728bb9008924c02e2f47680008bfe13b12e1005a0085c05904fa6c9650089690f9ccbe83cb0081e3755c665308600853552036fffca0007b5f61d7185eb3a006d0ad8a1e1a9d5d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119696,0x8d098ad57abab41008718a6118e95dcf008b12695f27ccfbb008514d004fa278590087de25a62a7dab200819f55909cae78f0085468339c1d36c1007d912b70e7b1dc1007fec84080f312f600731f2700cf9085e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121390,0x7d395c2ee2cc91b007d4c903460a90ad007d576fac013275700777b832f568bdb500790219248da445c007923be87be23ad0006962d143c0a765e006db1e3701952a36006f28fda81a0ba8d0087edd0762e14ed70083035d23f7147c00085f3cce5d5ef694007ff1d8d8189629d00839ffc0f0e191c4007d5ed845215b6900081011761cd5becd007939000db184fb1007b0dd5df78d5b4e006f58505bdb020620000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124004,0x7900ef0954cc0aa00791066bc1eacdfc000000000000000000073129ba3db0331900738e21cb3fffb3b0000000000000000000650b43774387e0d0069bf69857c0bd670083b0ea400e347f7007dc285fdb8cced50081abbe8f96ec776007ba49241d153be0007f58840b038da9600791aa2d02a88584007b9d3fcbe233dac0073da25372c55c870075cf0f3a65f39f1006b630bb585e4d280000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126271,0x73a3a24e1a39dd60000000000000000000000000000000000006ddaff6d301936700000000000000000000000000000000000061139804055a3e6007f68d1ff86af1bb0079747cfc55d4aac007d5d989112f854f00775428d6ce2aaf1007b1289aeecb3d5a0073b9108bd3ebe8000774190757b01a0c006f557b9cb09854200717e4a0621299c300670b6f7d1a8703a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128272,0x7b2094195a5ef32007527d1acc1a41fa007912a0993aa58150073088838e3367490075a3c37e9c39319006f48e2533bf89270071d6ba2120093c60069a80ccffa1863c006d122ec52d5978e005d497750a93cba70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12651199031302737946230197488341101957937696776617209832803277

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

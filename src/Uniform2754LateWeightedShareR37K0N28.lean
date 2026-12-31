import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR37K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,37⟩
def factors := Factors.ofNum 5538 10715 6257

private def p37 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d550857623f24d9000000000000000000000000000000000000d750857623f24d9000000000000000000000000000000000000d950857623f24d900d1a4a6d3aceee0f00d150857623f24d900d3a4a6d3aceee0f00d350857623f24d900d5a4a6d3aceee0f00d550857623f24d900d7a4a6d3aceee0f00d750857623f24d900d9a4a6d3aceee0f00d950857623f24d900dba4a6d3aceee0f00d9014856b0e6bd3⟩
private def g37 := p37.grid factors row 37 Table.last
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) (Suffix.last factors row) ck37

private def p36 : Recipe := ⟨721,65538,0xd772994f8b3f5ef00d7482c400edd5a900d7ee9de21a46d1200d7b6158603a989a00d9497759333750700d9225883029a9eb00d9b4c2245990ede00d97ae757a939b6300db19286911e57f200d9c1073612ad4e700db0d01622f0a78100d1aeb013799e231⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨485,65538,0xd961d0dd089f78f00d963ea95ded1f1a00d965555758aa30d00d9240bf937190f700d92f97a6cdfaa1600d93677bec7bf60d00d30bcd111f1f14300d57ed3e5d751bc600d7067308efc3b4200dd69d95ca63a0f300d94c5d24dba174500dd872ebbf58ccb000d964b19b416472c00dd948a6c7c1e1b500d9665461af55bb800dd7f5567ddcb5a200d93af0c1202f4e600dd19384d5457d6b00d7313992c4f8e3700d5b66d1da16222300cd0d43da15d7a8d00d9635054756599b00d9656a0d4b9812500d966d4cec57051900d9257f41be1926900d9310aef54fab8800d937eb074ebf77f00d31498e70c1cd6a00d58339d0cdd09d900d708a5fe6b0324c00dd05590d4b2f6e800d94d9f1046e704b00dd1af6080de024300d966198123fb76600dd252a430e2063c00d967d3d91c1bdc500dd16a473e6601e900d93c6409a72f65800db98cf2721ade7f00d7336c88403854100d52d742ee22644900cd15cee77881f9b⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨370,69817,0xd7b34e9e01bacf300d7b72669ecb0d370000000000000000000d701d145e1daeea00d710450903eef850000000000000000000cf856032341384b00d1d7817cc505c3800dd64e884811f1e500d9377a656d6b40b00dd45194c8b26ed500d916d248108900400dd10f54e0e17fad00d7b9dd45ec8472600db8eed25bad370f00d719e39bea30a8800d99d22a05eb8efc00d36078e65f5dc7400d166b5881decf4e00c9048fa64c4a6f80000000000000000000d7b755b346d817000d7bb3138a0ace3b0000000000000000000d7049679431d47f00d71317a49fee9ad0000000000000000000cf92602ed8b42ce00d1df63f1f02cbc900dd04736497b137a00d93a07b3fc4e1da00dbdc14153df357100d91935ac4254c3f00db9119398c0073b00d7bdeab2f37a73a00db2696e9f2a0af800d71cbef0528f69a00d932178c7492ccb00d364d4da5467ca800d1030c8d48cc14700c7fa90ea7dda32c⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨354,77886,0xd57b7fe80ccaac2000000000000000000000000000000000000d3785cf6a702628000000000000000000000000000000000000cd3b62aa8fc464400dbac9e3a414221c00d767ad8bdcc148a00db5b29bf419f29700d71c3ab8a533dd400d9fabc77816b4bd00d57f3dfff6072be00d93951e208645ab00d38eef34d97890600d702c28c41f3e8800cf4cdd23f05fe9d00cd7b3b00ca363d000c3d2f66c8024efb000000000000000000000000000000000000d580d165e093ffc000000000000000000000000000000000000d37e0488c8ea90e000000000000000000000000000000000000cd4325a090b478600db3b21703c1062100d76c52ca9d3b27e00db0067751af8e2700d72004d94f616d400d977c4f870da01400d58497474075f7600d7d3a4e9c0b5b2d00d394c1cc9e730af00d5849af232110bd00cf52250617751c600cd175d4d075a7da00c3cb22a15ee29b4⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨575,84008,0xd918705d20be25300d53a325d94274e200d7a4ff621a702d600d3c71ff611696d300d716f3e932ca9d700d3100e394c6ede100d5312d0721adb4100cfdab6366044a1200d19cc16db12ec3100c9ea5bae194b45c00c7fe12c086e4ee600bf49497b45a59f8⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨636,89036,0xcf2f438fd2d95f100cf38e4112ebfbd900cf3f36af07faa0100cb6c7255b27f50d00cbaf92e57b14ee600cbd5d26cd993c4c36c310aa5ed04717300c5979631fc3b55400c717b0b536981ec00d71826a74baa3db00d1be28c0cedbb3a00d5882967047426000d12ce89118392c300d3da419f463678a00cf43856fb56624700d1c8cbd49ca474a00cbee17c73ba4b7e00cdf083a64d9895100c74623ca813598d00c50cee2c0a0bd9600bb7a3219200d92200cf31cfe1e934ec700cf3b7063451b4ad00cf41c3011e562d600cb7126aaa6d0d0800cbb4473a6f666e200cbda86c1cde544836c329eb0c0692e8800c59fc23e4e5572300c71bc6bb5fa52d300d71f63b54d3c91600d1c126fe2394b3300d594dcd2db1537500d12f0276727a98000d3ec664fc6a9cbe00cf4611c1cbc1b1d00d1dfca3103096c400cbf2cc1c2ff637a00cf0cd54ddde98ad00c74a39d0aa42a7500c51d41a21d5480400bb8557fde5a8a30⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨689,92958,0xcb534b367a80ea000cb5dfab5ea5d5dd0000000000000000000c79893d5964c41b00c7e29300296a7e30000000000000000000bf8a585d806bf7300c1ee14c2511ef0000d35d33e0ab4a29400cf11386860708c200d1d39e0a1c4608300cd5f99c7413a6c900d10d4eebaf27c3100cb656ba9313b32100cdf6666a89c12b800c909feb8e4b98db00cb25798e0d7531200c373171330a3a0900c132e841df6edaf00b7ac9e377a9ef200000000000000000000cb594da27bf1f7400cb640c37a5a49190000000000000000000c7a2d8a035af8ba00c7ed38580fa29630000000000000000000bfb9f13ef85ec3500c30136812209bcd00d36751f6a20c0c600cf15259bef1fdaa00d1e46423142fdb500cd64efb0dea53b700d118661dbdd844d00cb6b8771e451c8e00cf07ff1ebe3763300c90f7007311c0b100cb39ef0174a58bb00c37e086280a0bc500c14693e9a8a69ad00b7c058c7d031467⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨730,95073,0xc77bfc010f55e6e000000000000000000000000000000000000c3ec9f5e6c45770000000000000000000000000000000000000bd33e6637f02ef500cf90a7eae56746000cb368e724b892c300cf06960aafdc29000c9872d11a3aaddc00cd287e9d2f3a51b00c785931e27849ec00cb11b2ac70244cc00c51b445c790160800c742ecf1c5ffca600bf540826fdc953800bd4ec10df660d1e00b3888be6c5c275e000000000000000000000000000000000000c786bc7cf3215f5000000000000000000000000000000000000c3ff392edc273a1000000000000000000000000000000000000bd5a11314a7347300cf9ceca787ad25800cb3dc747c431be100cf106c61b07126800c990d969d4cbe2a00cd35035e4f9304b00c79071d4eb9d71d00cb1f8ce710a80e000c524f6cbadbc13200c7580b70880195800bf6768fcffa1f5600bd64f45e973100600b3a6dfcad410c06⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨967,96187,0xcf8fad7b204703600c765a9906d681d400cf02b9ef7a05a4300c5bdccd8dee02a000cd1f3ffcd31d1dc00c3b52898f2fbcfc00cb01614813ef93000c12d2f8e9e4509b00c7190006c9a846400bb13703dde0a13d00bd144cd909499ef00af5c837f73008d9⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1424,97215,0xbf9ed30f8d891ca00bfae4b34d70eaf100bfb8741de6ba2bd00bbc177e83acd1a800bd0b52e02e35e8e00bd23973644f2be400b38d9d8296f8e1c00b5e04dc32dbad1700b7456a71e685aec00c7f49061ca1f6cc00c3806791671dded00c73fd15e723af3c00c1d64673ee4cb0d00c55b64ed636737000bfbf601981a963600c32bd6f5a0a7b2200bd32fd567c1c51800bf2afab421abc7600b779991877e910c00b56849a5255067600abce60e6f9f98b300bf9ed30f8d891ca00bfae4b34d70eaf100bfb8741de6ba2bd00bbc177e83acd1a800bd0b52e02e35e8e00bd23973644f2be400b38d9d8296f8e1c00b5e04dc32dbad1700b7456a71e685aec00c7f49061ca1f6cc00c3806791671dded00c73fd15e723af3c00c1d64673ee4cb0d00c55b64ed636737000bfbf601981a963600c32bd6f5a0a7b2200bd32fd567c1c51800bf2afab421abc7600b779991877e910c00b56849a5255067600abce60e6f9f98b3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,98052,0xbbb1f7dabff08dd00bbc1765bcf7264d0000000000000000000b7ec66c244ffb6300b924a0cfea8eacb0000000000000000000b1040bf05fdc1ab00b324936a98772e600c504c3b9a119bf000bf8f04799c9669e00c34ab85c0dbcb8500bde4cf599eb935800c16639939798cf400bbcc4708894cad600bf3b3d30a0879d900b943a6754d434c400bb5e5b0779e9f9d00b3b20c4476000d600b17fb652e3e00e100a7fa1fef93c6dcf0000000000000000000bbb1f7dabff08dd00bbc1765bcf7264d0000000000000000000b7ec66c244ffb6300b924a0cfea8eacb0000000000000000000b1040bf05fdc1ab00b324936a98772e600c504c3b9a119bf000bf8f04799c9669e00c34ab85c0dbcb8500bde4cf599eb935800c16639939798cf400bbcc4708894cad600bf3b3d30a0879d900b943a6754d434c400bb5e5b0779e9f9d00b3b20c4476000d600b17fb652e3e00e100a7fa1fef93c6dcf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,98052,0xb7d585aaa39629e000000000000000000000000000000000000b525ddc1693ced6000000000000000000000000000000000000ad8653b44d72e8400c10de9eb1e7452800bb9d03919fb9e6500bf56f5d776d30c600b9f7862f5f6918400bd76132788a069d00b7e283a26ea304c00bb4e6ed727af8d800b553b94b91abb2000b78018c9b8c5a4200af9314096ee6c7200ad9bd39f958e10a00a3dc769d312b1b1000000000000000000000000000000000000b7d585aaa39629e000000000000000000000000000000000000b525ddc1693ced6000000000000000000000000000000000000ad8653b44d72e8400c10de9eb1e7452800bb9d03919fb9e6500bf56f5d776d30c600b9f7862f5f6918400bd76132788a069d00b7e283a26ea304c00bb4e6ed727af8d800b553b94b91abb2000b78018c9b8c5a4200af9314096ee6c7200ad9bd39f958e10a00a3dc769d312b1b1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨784,97881,0xbd1900e38b73b8500b7ae4d6f1062eff00bb65813253d1c1d00b7068d53dd63bec00b9856194e09072600b3f471c603950c800b75707fa333888700b14d64334c5389300b3733f3001d9e3100ab2325cbb1ec47800a97531c86b2a872009f65f0696031d85⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨404,123023,0xb1fdddedfd947f800b309e02eff5695a00b3110ff1a6391ab00ada3b27ccb350da00adf9e0b0b1ce12600af157db7570614b36a3c01cbb844d84200a746b76d2c73a2a00a7c09291dba20ec00bd60bac15cedb9e00b78affdf1b4241900bb63feefcd5f72c00b57bd81d7d5e80000b92d73317e5fe0100b315f55c401fb2e00b593d37ce25075900af25122ff0adce900b1328177bf623a700a9059320e8051d900a5ce417eb061191009bba02281fcf29a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨290,119608,0xade8949548977c800adfcb840b61e6a00000000000000000000a9ad394986d1a0d00ab042e1339862b80000000000000000000a13b63e370b937b00a3864ec3810f72900b93653d1a8debec00b35c8cd9d3b40c100b741e5f64b2204200b158d70c5e426e500b519b808d8f24e500af05674d0fa198800b18d7e9c61c62e000ab22acd0564402400ad58cdeb4cf09ad00a526b1261834f6000a3032766e7d5b2d0097f142eb68b65c6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨320,117707,0xa9ef14fb0796283000000000000000000000000000000000000a5e91aef0518e7a0000000000000000000000000000000000009dd909fc836067b00b520f4c802e5e3900af4496310c4b47800b3310880837e21a00ad4791288fc7d9600b1118e25445efe800a9fec799f2de0e100ad8eaa32df7c1e600a7202fa86dc859000a96d5fcd65bb53200a1085951044f145009f1546fc853e7320093becc14613816b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨356,116729,0xb118c93446157a700ab3a263f9596e3800af2ac9d41fb693900a93faf0c0e5585b00ad0dd2cee23c7d200a5f48ceebfb6a8a00a986b37e4b33d0c00a30c26165e60c1b00a55525c9f80e28e009b5d3fcae2e8db00099f4f7d7da46559008f2723e37bb15f1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,117232,0xa1b799142927c0400a1c94f7b30ce3f100a1d4f18c0bc8702009d73cedf73addf5009dbfa4d6edd2e78009deadaa726d0e0c369383cfa5e2ddd22009720b6fd19dcbc800978cd3cdd05d71300ad16657a858888800a73446ed6bd0e4e00ab25eea307bfbcf00a5365535588d40300a904abc996771b200a1dcde7bbdf0d2700a56a2670719fe8b009f03230aa11af5100a116e13b27b81de0097cefe3ec93a32f009595b4c878c31ce008b843cf3f660d58⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨260,117951,0x9db19a0ded36f3f009dc2864a2f1ff1e0000000000000000000997f0211d7a9cea0099cf6780445430d0000000000000000000911713913ab3e91009359d0b50ab869000a9109ad47021c5e00a32acd5ed086a4d00a71e841de1ab95600a12bd0e7cbff1be00a3fd0e4a43979e4009dce59c0849da0800a16a8a250a4cb2c009b02999de8d338e009d3aa0e232dad170095051c59162e75f0091d925ce7ab49810087b8bb9c00c47e5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨290,117935,0x99bde04fdb8935500000000000000000000000000000000000095b6b355fe22eda0000000000000000000000000000000000008da525da1da21f300a50c594a17f659a009f24557c68f754200a31aa8871be2eea009d2688c253b46c7009ffa6b89e3ca8fe0099cb6e16246ad0a009d6f9629d0b3841009701f3eff4c0e2800994e8d5a71488da008fd59d9f3a48b59008dfd60a30878dc700838da0ef8405c51⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨326,117875,0xa10c650f34cb4dd009b226e965e8bdef009f1acf7cf45e646009924c1b0110ccca009bfa2cf9064baf40095c6c42c0f9419400996ac78c3b439330091e2c3d898ed6fc00953961f87e7feb6008b3807dc785d31e0089cdc35202cf9c5007f07314c7cdf9fb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨285,118824,0x9192230c89adcad0091a23ab32e646410091accc5e6c40aa0008d503f8dd67b03c008d9483a4bde021b008dbb6947e7afcde36835e8cb42efaac8008702f7bb22aa9220087638f1b90a5bfc009d0e21f1b050bbd0097210e03904c04a009b19690ad550e9e00951f2fd39308e160097ecd1d73e8ab610091b3ffb913255e2009552054f8c274e4008dd4180a5cf1b5c00910152c9a773c3900879eac77cec8565008577389bba7b25b007b5d185c12dfd79⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨229,119746,0x8d8e83f3813e6ef008d9df431dd813850000000000000000000895c0379c99d2330089a48261408a87e00000000000000000007ffcf5330f3565b00833789c162d648f00990a9f74296299a00931a6d3ccaae81600971411a139a77b20091173ce1b2bdc680093e3810eecb2635008da8bdd33ea92ff00915397bc1732b0c0089d503ab390786b008d2335632c5ec970083d5566ac8032250081b8a2db084259a00778f067b12836d9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨255,119792,0x899b888a8b85d63000000000000000000000000000000000000859056cc8b36a820000000000000000000000000000000000007d8216278da5fb7009507b81c805274d008f15c94edea5e46009311885741e45de008d13a6c7f09552a008fe2dfbccfd6abf0089a7f1dacb07560008d5999d9da00c990085d617839d53132008936cd45ccb60c5007fa8f80b14021d7007dde81f4bd3b47500736d1247476bf09⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨281,119721,0x9108b2668ab4823008b15351894f8733008f12b10f99ae9d200891341a3b903a42008be48caaf169fea0085a5bffd55f8643008956a32866aa2170081bad974d965440008524ef37aa98bfb007b2000aba05fefc0079b90987e91d065006def8dbc4b0e76b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨222,120617,0x8177c7081995823008186b397da116dd00819080d4262c746007d384ecfc3f464f007d76edf50ea9f97007d9a9c490ca53773673508a4c39462770075e4ec1279fa71300774b9d44a1fe296008d0b55b4d8eb3b70087153ccbf9c68d3008b127a1e4d6c8e300850f8dc6d36175a0087da3d5319283890081972e5aa484a190085418b3e3f8de46007db1409a37e61ed007fe774d352588350077822d46aa43a6d0075722e0848ccb47006b57a04335c64b1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨173,121423,0x7d7762820eca3e8007d85c49adf25e6c00000000000000000007947265976b341e007989f605f70599a00000000000000000366ff22f25fdb7834007327a869d09d33b008908a6c6431054c00831038f7ad325b800870e6352cdc04f6008109ada0f0968e20083d3e27b1290a21007d8fd12d62600b1008145718f3982acd0079b6a6eb8d805a2007d164c5e2a7789a0073b9f41777cc0830071bc2504d126b8400678d5dcac31600d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨204,121319,0x7986fd03ccf9ad5000000000000000000000000000000000000757c1a19c655b7f0000000000000000000000000000000000006d7cee1c633b731008506c91e45c5105007f0d4948d747f7800830d4b997e85ac8007d0822decda157a007fd66b613ba5f6e0079929db907baae7007d4e02354a111b10075bcb6508ca9e5200792be295ad045bf006f97012c35bedf1006de5745ecb95dfd00636f9657a66eae1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121096,0x81090847a62b7aa007b0e7b22222148c007f10158c0335733007909d56f7ecde0e007bdb9e1a656f7cf0075945b6baa7a1ac00794e40bff9810600071a86d6279627ba00751e1702a6d3b28006b1d0b0ee5071f20069b495bc7514a9a005dfd83190b89cbf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121642,0x7167df6c1bba3f9007175923cf4009df00717eb682bae4096006d2ccc836717009006d66af8eeeef411006d8769121b809cc0061e4c290eb4490c0065c1a69d829ba950067331b93f966291007d07f51f6899b0100770c6f70773e61b007b0c73b980ad02f0075047fb9ef1a51b0077cc76dc2c2df6d007184c44ffd181e7007536651468fcb6f006d9bf9ee122bde0006fd5ca5aa732d1c0067674b7ea51386900638ebc551b2906b0053fdb5924c2b953⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122203,0x6d597daf9fc5563006d66d7d93e0935500000000000000000006924c352037ec1d0069632634a4f807300000000000000000005d72b18d36f10a30061c18686677dd640077f71a783f9cf1a0071fdee50f765dd80075fdaa8030cdbbc006fed5f4f30d51670073b545745c6fb2e006d700d008cb8c0800712c75457de742100698c35657d63aa3006bf1b13bfd706f90063691aa6369b8db0059cbf44f53820dd004b5b58b77168a6d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,122168,0x69548c74b525e470000000000000000000000000000000000006535cabf2fb49f4000000000000000000000000000000000000596d573d8635c930073dd88536e43d8a006de40e15622054e0071e4549f0c1c2bf006bd5480d587dcf7006fa102832a860fe00695f08879c0c026006d205001454e1fe00657153680a51dac0067e1daa1b461c83005f056c229561ae1004f84bb33c67660100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122367,0x6fc4e9c7e86b86b0069cac6c61fa652e006dc9c453f8a33f90067ba80e8434f741006b85e3e482d1333006544637292d9902006904283428f061d006131c94cc90e6d100637f2ff6cf78b5a0055a897ad9e83f510000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124079,0x5fe87250317260000610338b76ad0d2800610bb6b00e06b5e005b20f78e9dfb558005b8927105f78d5f005bbc71f2655b806004d06527584e58cf005140c7d0cc8b90e0051b723d69dc0a8d006ba40bd7c8375d00065a6ebced1c2d8500699fe2d63b844fb00638d02c8c08ac8c0067527c8849c2c4f0061117ffcd456c1c006398fbdcb38651f005bdcd967f5c838e005da34a0e75d5a9a0051fd1d0479433150000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,126726,0x5b8ffc4d3d5c37b005ba81ea251f8917000000000000000000055a185a8290815200572ee3bc224126a0000000000000000000478b2f2bd63d8c1004d4ac7636af8f5200676f7fcfc683c2f00616e99ad2c2ef0200656349bc1cecb18005f4ed28cba5e293006317eb1e924bd7d005bb8169d7d57e0b005f4859426335749005768d03678b485e005967575f3515c6a004f067daafdb26230000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129023,0x574648014a9157200000000000000000000000000000000000051688c21de0a9570000000000000000000000000000000000004397806d28a8b33006331d35bc22920d005d2ea72a7817a89006121f95462b5d62005b0e73082807b72005dbd936b810b965005756fbf7a4c4f4c0059fe69f3242e12f0053037c65afffcaa0055284e89210b5d600498b7043c6a9a450000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,131059,0x5de88ef93e7d5840057e01c0340f797f005bc7050c07e806c0055a42152b567a3e00595439e0603a41e0051fedaa2d88324b0055751b9d203caff004d418d55d6fe25a004fa8a1192a0b8fc003fe728acc1bed7a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 44424698366117171216072101904949399030412886305834636132
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 55650694612898882262919268373553155409169638646592582588
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 68579902035459982584455243335574627121403904510184178990
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 83335412229535035104406990299166687402756036219642490033
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 100042706793037806764689838590363895626617962969970663551
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 118829979440517532696576767996769553926825311762666078845
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 139828506190105660042557890751526986712214110535463825011
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 163173061862561587471158848722132187705911452887582504255
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 189002381386097798023786531817856945253034868689158230217
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 217459664666597612312758861745003567956215334438059325338
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 248693124057741785336264171409392297422367055399043518353
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 282856573747101733616119132736577761071691881230372414354
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 320110060660597082881444682818143325232444737612606693705
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 360620536777444606225791432428251400336246347169368271685
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 404562573039813982278659327122159364214531439909978887669
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 452119115335154322666500480994611831242413771316783493779
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 503482283324155928188871162431159080754606189928300069461
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 558854213183410775708957240755930559818089963524750880324
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR37K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

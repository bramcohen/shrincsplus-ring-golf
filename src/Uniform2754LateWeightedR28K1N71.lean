import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,28⟩
def factors := Factors.ofNum 4255 5077 4405

private def p28 : Recipe := ⟨0,65537,0xcf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨33,65538,0xd7133b7c325dd7b00d713f00a4d2cb5000d714669fa8644d800d7530b384bd227000d758ae40924b72900d75be478ecdde8100d731e53bee1a43900d75f5de4a141b5700d7780bdfb78c68300d94d6b1f31d853100d5433bb8c54218600d9b7b8a9727fc9f00d5a9f03e3ae0bcf00db1fc1ba79916a100d714b769ebdbc4b00db7389554d4918400d75dee39496c27600dbccc793fb9132800d7872687de05cf600dbbf39dbaf905a800d1d35fffd1d669b00d70f99ccd2ac84f00d7104e5aed7b62400d710c4f048b2fac00d74e479a6673bc700d753eaa2aced08000d75720db077f7d800d72bc100b533aca00d75939a9685b1e700d771e7a47ea5d1500d5c31ea141260f100d53f2256ce3699800d729875e8858c9a00d5a47668c30dc3600d785664250f59a600d71115ba8c2a72000d7f660e42bd9e0a00d7592a9b640dbcd00d93586e1486740f00d781024ca51f38600d918ab540189b4c00d195d78919062f4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨53,65538,0xd75640328915b9300d757e8c28b3fd870000000000000000000d72530c5a5252db00d72ced07454d7660000000000000000000d3b8719ee1d2e2c00d520b2db01d23c100db630d15786305900d744fb95fe3556e00db7c49fc06adb7300d759962c8efe7b500db86ad44eebd89d00d7590ac47b148a400db7386da9de1ae400d731e2d96e93e0d00db1e7edc05558bc00d54fbd4053ec10c00d736f3a232517bb00cfa616e987028460000000000000000000d74b28f6c1dadaa00d74ccc26d6128210000000000000000000d71898fef7b693600d7203cced9357750000000000000000000d37f75c802c898500d50342cc80bb4b400d7e6575d367b28200d73c33d37ea7aaa00d904d82bb9f97d900d74fb10de96e9a600d90c6aa8a248b9300d74dea7f5c8c81300d7ffcaf2138630900d725231e11bb38600d78a172d775663d00d531b90138bf4a200d39a4a9f7ad291b00cda7b7397d5a639⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨42,69774,0xd5dbfa6505f9803000000000000000000000000000000000000d540d2f6e06439d000000000000000000000000000000000000d1bba931bd29dc900db71cf37a7ab8a100d7433e6a4dad02d00db546c67cf986ba00d72522b12f922ea00db2482d0073662a00d5df00e98fd1b7f00d9c2a5897a644be00d54b0f04c539c5c00d90ec6c843a586900d31937bc13ae99800d3f4c84ababa7de00cbb81bf8c9cf48e000000000000000000000000000000000000d5b785f8b99f1ff000000000000000000000000000000000000d51c1c23dd78942000000000000000000000000000000000000d13de0ae6a6fa1f00d7ff478a6eb36c100d732335b0d86acb00d7d80749b6c720200d7135e4630763bb00d796a9febd9b8db00d5ba750e505d52200d73a597cb380c9a00d525fd6adb5673600d57987b4efd16d600d1ae36ca23d0d0c00d14c0d229d2131d00c9d1d4d21724b8d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨166,77010,0xd753d9553002d1100d57571a8127a13100d71d772a5a8868e00d52c852b1d5dbf300d5b92915956d07800d3a2fbbc115fda600d52e0b9b866aee500d1d4bf085e54d9800d33754c7d9258db00cf0578dbed93d3100cd8566db8e16cf200c70523cc23bf708⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨398,82306,0xd13f96f3e16833a00d14700b3c689fc600d14bdf17039b4b100cf0f16dbf77d13900cf303b29e99f4ab00cf431d6797ed96c00c7afd65ae71401d00cb0116e65f23a0200cb5207adb96e3c100d7b148e7f02872e00d363afc325fc9d100d74bdcf03a64cd100d3094eeccf46c3100d5c806f56b5c09600d14f303ed64d37d00d50a9c649b1eb9600cf4f190a65be9a700d1b132e5a105e9400cb8390f7b73074000cb48683ba6a755b00c306c430567cbbb00d13d21f9896223b00d1448bb96e83ec800d1496a1cab953b200cf0c4e12c47698200cf2d7260b698cf500cf40549e64e71b500c79ed5894c1216300c9f9ad63f0c64a900cb4dc77952adc1200d52f089e611a87b00d3614b131e87ab900d3d268680d7172100d307803fcc5a37500d341a8a99b3a4b700d14cbb447e4727f00d17a8bf9988834200cf4c504132b81f000cf36551472fbdf600cb7f50c3506ff9200c7baedd485957f400c1f83af63c3ead4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨455,85891,0xcddd51714ea23c400cde78960a73fdbd0000000000000000000cb92d4a876c98bb00cbbeac110b559290000000000000000000c578785d295cfa400c769a2d53447ed600d564f79c81ed78900d120416224e25ed00d5060779a357f5b00cf9b82e9aa29e0a00d358421f0819e5800cdee9f60fa08a4d00d1840d124b2df8900cbdbb4fa14e045c00cf37495ded3ccf400c7f56c4d75de11600c77ea40cb9c093100bf4d2ffac9cce1b0000000000000000000cdd4f244105877500cddf1ba7df69c370000000000000000000cb88ee0c7384b2700cbb48c5011505e10000000000000000000c5579d363cbcddd00c757e6123e5f7c900d1f4cc93ec4df6a00d11c23f90fe0d5900d1716ae8bb875b700cf955060275707600cfe6f204ed6037800cde627bf600404400cf13ed6ed3b9ba600cbd170f616c8e2b00cbbd514bb665dc700c7e2e26798bf39100c507fbd5824e85400bf139c8cdc56fc1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,87969,0xcb583a362586f44000000000000000000000000000000000000c92641d69a4e4fb000000000000000000000000000000000000c34e69f8940188b00d30d63c54870f4a00cdaf1f84641971400d1825d6e0fe33dd00cd2c58d483817e300cfee3ae5b7dbd2600cb5e045d08d02ea00cf0dc5c8aab239c00c9403de62fce3a200cb99bfb7ab8896e00c51ac567c79db3500c3e477cbaa4b2c300bb725b7e891f4e3000000000000000000000000000000000000cb4d692df03c444000000000000000000000000000000000000c91956331b46d13000000000000000000000000000000000000c32504b9859530200cf7a8bc1b81809500cda4aedeee62b1300cf10d398b49bc8800cd246b1630b8acd00cd5e23e1e84f2bc00cb531f8f461169600cb805e97e1959fe00c932fd4670d1d3f00c925c8f826e0dd700c503c94bfcfa8e200c14fe06b5df0c1e00bb22e3460d81db3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨410,89666,0xcd0e886e64f5f1000cb25ebfa50e4d6b00cb7e5df1844cc5800c98ea6d63cb7bf900c9dd0b8fb5f523600c7bba4038840cd000c7f4c6dc3fb3a6c00c57140dc299a12700c55eca02891e7ba00bfe0b6bbbcf52e700bd999776692427900b708e458a7feb2a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91686,0xc3ff8de94869c1100c507a0637891b4900c50cc8206ae2f9a00c14d6f45172fb0800c181a63cf6841c600c19f668de589fc88cb99f026148c170f00bbd6373e5ad150f00bd35831790cb6c000cbef39e239161e300c78584b1145c94800cb51b9d0bb3ae6100c7003bce1077cc300c990ee759fd5de800c5104b415e0477e00c7857b1c7e77f7300c1b247986c4218000c3da5680505f2e900bd630c4d68d293700bbd235b5ba35d1900b391c7cd6bccf0800c5057feea3d359400c50d595d78302d600c512811a6a8172700c157ebb251af40a00c18c22aa3103ac900c1a9e2fb20098c98cb9de05127b3aec000bbebbdd41d3f40f00bd404662720263e00cf00f3f494c6add00c78ce9d78059b2f00cd5e76fb02cad6d00c70527a2b084b6c00cba00df43fa547b00c516043b5da2f0a00c9942c09499d2db00c1bcc405a6c1a8200c5ec3ad3976745a00bd6dcf984a098b800bde3cb8c5d03e9300b3b3ad5cd9ad570⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨624,93226,0xc13b3e492f87f6c00c144270edc21aa60000000000000000000bdb1edf0e54c57f00bdef7e01c8bcfec0000000000000000000b76c1824216d38900b95172c760af00100c936efe6db4ae7c00c3e5d06eaf6d77600c7a1931dec2782300c33aacffdc6faf000c5e9b995b29d32d00c14a5a95e6d1c7000c3dfcc911463cae00bf0c3c547e6813f00c13ed53d7ecaeae00b9d1b78056574a800b94eca322077e3400b109d46957a220b0000000000000000000c14ab2e81b8c51700c153bd8e6a5267b0000000000000000000bdcfea21b17400300bf0728b465d6b600000000000000000000b7bc452b9f17e0800b979b2fbfbe54ab00cb42aa63688073100c3f93b5ba1446bb00c9b153528517dff00c347df4043e1ccd00c7fc327dc021f0a00c15a082a106e34e00c5f1e5a06d50aeb00bf1bea5067e40f500c34adbf8989b42600b9fbff1aa9797e600bb5b6b02948168d00b152e32fb64fbf4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨703,93589,0xbd8ee4c401da55d000000000000000000000000000000000000bb2b038542f708e000000000000000000000000000000000000b5408b16ecf830400c57e2d5a142819e00c12a12e2ada120d00c5002017509c5ba00bf81ee35286111e00c32d3f38d2a9f6300bd97663dad326db00c12a88f1a30a3cd00bb4c26a20a08f6300bd9585ffa312ea000b709192353f1ee300b5ac073b756cbe500ad333734e98dd07000000000000000000000000000000000000bdafce7ba65298b000000000000000000000000000000000000bb4c822dc9745bb000000000000000000000000000000000000b5989f308df40d400c78c97c001fabd300c13dad536a7464a00c709c94d31bec1800bf9d2f070343a5100c5389c234f5c2f900bdb89bc07b897af00c335cbac005897b00bb6eb5cda972a6b00bfa4d1d58f9198b00b73901fed7865a800b7bc2c614b92a0800ada8e6b6288c101⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨776,93560,0xc3e781dec31a97300bd92b2d7ff15e3500c346be77df97cf200bd06d12c37d92cb00c17fa359cda19dc00bb18e9a1dc866b600bf781c53605058600b7cab1f3784fc2300bbeaa027edca4b400b361a28415fa6d400b3fded7fc11554600a9e040b2f35ac03⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨481,98259,0xb7780efe5fdd00700b78333bbed1b5b700b78a855518d5c1900b3ee7e7225b41df00b51a3eaec0c9a4500b52e2fa9183bcdd00ad7c847c319097b00af78777f4a0e03a00afea2fb821b1e5a00bfd2fa23358926d00bb40bb98f0ab8c400bf2a16598ca473100b98bb1597ddb4ad00bd4decb1656057100b78f81cd6a102a900bb38d69b3a4004e00b53ad718b07db7d00b789a4bd3c3a19700b117e4521ac790c00afcaa5259fa935600a76b99036d209cd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨328,99132,0xb3ee1d48620cb4400b3fb0fd4b4c76ab0000000000000000000b157998a35de50900b182c494c89db1e0000000000000000000ab368a2ca5ab72e00ad1011467c2eb2600bd333a931b67d4500b79f9ecc484db3000bb8576db172d3d100b5fdeecf76252b600b9b40ae2ebb0a8400b50208e4a2b268400b79f8741adffba400b19f7186f67074b00b516d2147b26cef00ad73b46b17c88e000ad3cfe13e32088600a3d29886b41abbd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99278,0xb14cd6caecc1f16000000000000000000000000000000000000aded962df828994000000000000000000000000000000000000a90f46bcd1e575400b9953386f9c698d00b50fbf9f1d5a79c00b900cfa45be7d3300b34dc98c72ad0f400b7206b4c53f6bf400b1534d937ae8fec00b51419f150b8a1800af0f0793855759700b1712e1a032ef6500a9b0537b3b5bc6d00a99a11885196a5b00a11198f77260e02⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,99656,0xb70e9a4af0bee0100b167138b4e285fc00b5554f2750914c000afb67e9e59c92be00b37bd323862612700adb7e408b6456d600b163977f05f1b2300ab4f7c35634d7e500adc10f18851a02300a5cb01635b6606700a5e9755b8a2b348009d24ef774b94b98⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,100904,0xab04cdd298cc0ab00ab0c9645477d52c00ab11b2da7cb476100a747815f492f18f00a776f1eeda9b20e00a791f9bcf362c668c9fd2e38018eff4d00a1d743ff69af0e600a332ad4fb3996d000b369688d17d4cc300add7fc38e4253cc00b1c0fa612ecdc2f00ad1b2dbc6ff450a00afe86870f50d43000ab152e61d75a52700adb9c02fdf43c2000a7a320cc5a21f9900ab07be7f6da996600a35e2819127ca6900a32998d0a7ef1270099c00b7de26c85a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,101875,0xa7524b96043d56200a75b4ba326532db0000000000000000000a3c38be55fd3f0100a3fd72d570bbfcb00000000000000000009d8f6194a29df11009f5b643147d280e00afd54b116aed33f00ab2edeeef1da2ee00af213cdebd5762a00a969070906e668400ad3a0b9194a0ac800a7618ebd82ca85400ab2110d4a74ef2200a511f7027ccac3700a7747b6e579f61c009fd7f7c0155eac0009fa6302aa7e346d00972cde7e1a0eac4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,102011,0xa3c41c2662fbd00000000000000000000000000000000000000a144e4baba6855e0000000000000000000000000000000000009b63a676ab192f600ad3192909fe033c00a78762e8b35486b00ab78d238bd5234d00a5d36b72f5cef0800a99b1a2e536660000a3cd03d8cb1782d00a77deef4256347300a1652a27b5685b700a3f05680558b57c009d17f874eeef96c009d17ae47ed56b5b009368e1556f727f8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102217,0xa993ccd1ef1203000a500311cfba6e8000a7f099665f60c5600a331007a226089200a70d66b033a154a00a12a4aadc9c770000a3ec7483865dc80009dbcf32da78f70000a1315bafea38d2a00992ff362a0fcc66009952993197d4fa3008f6d8efc032e704⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102909,0x9d661eedbc7a6ad009d7039e27f7f091009d76f84a0955e0a0099c47cfe8275fcd009b00964c273a8ab009b11bd98762c4d000934099817dc4d5c00954f6c8a9c5d4c80095a72a0cd6cc1b700a707eda4eeb559b00a14dffbbfa4619300a541a56e4a1c515009f893319396019700a357f0b170dec0d009d7b6f917c3305b00a132b5a44dd392a009b1c855019cd743009d6d5e96df038ee0095ded028a82145a009589d23860f8c6e008d171a7ebb72440⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103156,0x99be2e5a658fef50099ca1a458cff51200000000000000000009725721f4e6021f00974b6078b01bba900000000000000000008f9e690026204b10091a8c980b71abf700a344f29e957b5d7009d9a226455c2b2500a18af90c9f62fd4009be21ef87d6c48f009fa73c77bd8e11b0099d24459deab7dd009d8075dfe1764090097642f8d8f952500099e67a2361a3e0d009325c008883554700917465dec5e428f00854172d22b8e58c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103020,0x970e5205ec5cc8f000000000000000000000000000000000000936ff88ecf6e0ab0000000000000000000000000000000000008bd3b264a1e0518009f80ee47b24f8050099e58b0ad54a183009dd48c28e134de300991df2560f95775009bf6a8acfba2d99009714054b92c18500099c72628d5040e5009399b365b57af690097152e63b1ce5c7008f061ef28a3bcd00089ca0b27890583f007de85d8d4942a34⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103504,0x9bc4840d7f9068200971cd188c8bc2a7009b11076e2391c0200954ba49817a6c2e00991efed8a879c1500933637bc4846f170095ee3d87957f10e008f9e953022a638f0093042bfd0685082008914059a35af6c50081c5edd9a11a48a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105584,0x8f1d500548d6b0c008f2ba7d9e8dfecb008f33c6da84bcd120089f5cc8ce9c3c44008b4186c9ab8102a008b644c29c10f381007f55106d13c69260083a111fb300d7bd00851d7aa101ffa550097fec772dcb526a00933ed4b76d0653e00972beaea4dca176009166f2a25f0a46700952b761cad876f5008f394f7191ec5c00091d4340755a8055008b7a439f8aa8df6008d839554423d12c00854af7bf148402a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108360,0x8b15fc8d827d196008b22e09a45ef4de000000000000000000085df3f0d8e8209e008734084b4df0bb500000000000000000007b00e76bc6113ea007fae11de76af5c500950ab4c49611790008f4952bac4dc654009330664db1f2853008d672abc074fed80091256236b51d2d8008b2b6ef215e619b008dbf494ed44a5c300875e34648615e86008990dffd636e65e008155489ae7feab90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110280,0x870f89b7604bbee00000000000000000000000000000000000081ffcd98849cd370000000000000000000000000000000000007708e94f5409ed60091070fe247d4d05008b4263b98990a71008f270390b5f5078008959331956c2521008d172f1cd9b06810087199a9439975b40089a54d47a0b0f0000833e1d203ba8a68008583f8cdaf6b7b8007d0111bcc6ea8230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111568,0x8bf557b9bb5c4f7008731ab0887d169d008b157d2f1f76ca500854282cbde2d3ad0089018304951342d0081ff42af36a29e30085762cb28da017d007f00e9e870437f1008136665207c2e7b00733cb2097bb37210000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13597613513424732788977862742599713211155216559847644465075804017

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

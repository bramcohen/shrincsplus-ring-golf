import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,31⟩
def factors := Factors.ofNum 4282 5249 4457

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨57,65538,0xd5cf43b90520aed00d5d0021c798cc860000000000000000000d72b99160fd3ac400d72e2d2214ca6560000000000000000000d74c374bac3ea8f00d76007212904ec000d90de125e138a3a00d50644525e4ac1f00d968383816d6dd400d55e331f282e0cd00d9e04140cb587f000d5d083d256c2eb800db3f3b04ca691be00d72fcff9aa6839800dba03d252db358f00d76c2722551e7c300dbba0cfd6e22bbd00d1c6d30629176440000000000000000000d7248b4cdd58ee400d725054a8709d1f0000000000000000000d77a1bf62209aec00d77d69cec9261b70000000000000000000d7a1d4dcd10bc1900d7bb3863564193d00d57952b2125d75700d54b702f8b039a500d5f795cc95e0dba00d5ba74f8705756900d74f8d60ba80c8f00d7255867166f6a300d7bd7d5ab60c04d00d77f828d2e51ad000d9208001fa84b6900d7cac226d6d516200d91e8309d9e931500d1f11ed17974444⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨73,65538,0xd72f54ec6c3eef8000000000000000000000000000000000000d70ec3414643212000000000000000000000000000000000000d504b7f99bd8b1900db2dcb1d5d4369f00d715659b279d93000db47e5097a5586200d72b6ca58876af100db56582005337bb00d73047ef47d4aab00db4b42ed6619e9d00d713092effc5aa900db0324ef937f09200d52f3547a1a51d200d70bf75fa182d4a00cf3121472094ec9000000000000000000000000000000000000d77f0d4619c7b74000000000000000000000000000000000000d75580c8eae2ebd000000000000000000000000000000000000d5457d6371df0cd00d7ab06d38b8321c00d75e923495275ff00d7d09727a1c055500d77a5289bb8d74d00d7e5d3221f8e91c00d78044b0f34d48a00d7d73ce92c0747700d75afaa5df6dc4200d77004d3ee4092e00d57bf0973e2d53700d369e33f0da211900cf7413c01bcbcbf⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨188,69044,0xd7c00ba8f4e0e7a00d75d210d91991a700d79fc598f16a68000d73e24b1b0d485400d76747b73ae6e0300d704348dcfa843d00d714de642842d1700d563c3faa50ce0900d5440a4f563208000d317ad7257a1ab900cfbedf8dc864c0200cb29104b59136b4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,76246,0xd3ea168dde640ac00d3f34bb5b9bdca200d3f957d28270d4300d1eb32fd943a06f00d30ec0d998ba2a100d31d15e80d4974b00cb93928b7efcd9800cf04681aca627a700cf5afb99ebab34500db056d707d2eba000d5b9b01b183419f00d9b28dc960b3fb800d56772f9aaee52200d949cdc63d9097a00d3fd768a7aeacea00d7b3966427be66000d3262e287a873ee00d5a222f482b053400cf8ff7d87b3b7ef00cf4a4323f86dee200c5bd496ffc58e8800d3e7278306fc96e00d3f05caae25656700d3f668c7ab0960700d1e761552111e8900d30cd8055f261af00d31b2d13d3b565800cb853108001745c00cf00cfb9eaa915700cf5763390bf1cf500d7781229363c66f00d5b758c8eca36f700d739c89cead012f00d56583370c32d8800d5ddc767c96514b00d3fa877fa3835af00d53d0d1d6eccd0100d324455440f32fc00d331b201ceb295600cf8c5f779b8219e00cbc4004084841fa00c5a79c8d4a5caeb⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨473,81367,0xd19a474f8bc187500d1a1b394c43e3b90000000000000000000cf7d6f9bf6e626a00cfa1e7bdb39ae5c0000000000000000000c9425bc48a8b8ea00cb562965a0f596100d9043691fe5cab400d3ad20156d67c1700d7947143d2cd5c500d345831f6a762f400d71c549c77a78c800d1a6d5f5ef6a0a100d5599d3bfd4e81100cfb9f81bd276a4a00d32bdea658665e000cbe8eebbff58cd400cb3b63e99ada9d000c3104bb6fb210a60000000000000000000d194af6a79c729300d19c13009e3be020000000000000000000cf764d6c1b6a3f000cf9a9e5d4ada6b70000000000000000000c928dce84b80a6d00cb484e7980fd82300d578021fe4d867900d3a8497baea657b00d5257cff7a2449b00d341a5fa573a47a00d39deb1de3b557900d1a12f7737ea38600d1f9997973e855300cfb295dd1d841f300cfb8b559509994b00cbda664ffac02cd00c7c04c4d6338a1e00c1c8b2e1c078f4c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨475,84935,0xcf36532fc0eef3a000000000000000000000000000000000000cd13e87a986e6ad000000000000000000000000000000000000c713f923ba58a7600d5b9a2b922d892300d166455b9f2d08a00d5481b1adfd2c0d00d10301bcb4e631300d3b463480eaf48500cf3b07ff955054400d1ee2d958e5688c00cd2ab3bcfd825a400cf7f5c9f1f3d77700c7fe8e23be90cf000c780570b1980e3d00bf13eb1da59a8c2000000000000000000000000000000000000cf2eab37d141da9000000000000000000000000000000000000cd0a6e5819cbd9a000000000000000000000000000000000000c5eabcb496a75aa00d340065c0bb913d00d15f68269c6734d00d1ddcf8e9041c0000cffb3726e94f69d00d13ed40e56ebe7600cf335306814631100cf6b1e0df9d108600cd20fd1555560cc00cd1b81c082bd45800c7dc4c4f2ea0a9500c512df753bdbe5600bdc081d7825026d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨450,87982,0xcfe6089579ea18e00cf03b002c7b660c00cf5d7ccad7cb02100cd66bf459fc3f1700cdbb29ec73d524500cb96353ad70cc6a00cbd51508c84809200c9532ee25a5fba700c941ca582bc3e3100c387d96538291a700c134c060600194000b968a3744499b3c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨308,91080,0xc7c96fded991d0c00c7d7cfa3b0b913800c7e1406808c6ef600c51d828e66c2f8a00c54d78fb9e8429800c568cd10184a8d774bd30a79a6ed977700bf6d938e1f291cc00bfe6e046ebf8b2a00cfba521233fc97400cb5cd4d22be369800cf2f18aa05acd5f00c9ccb385785137800cd67e83dd7f8e5a00c7e7aeeefc0c17300cb5943fdbb5582800c57a24863c7108400c78ce0ed0fac01300c1188e668fdafac00bf44c2a0342e76600b7053a9e34d624300c7ca908a51fef8a00c7d8f04f29263b600c7e26113813417400c51e8718cd471b100c54e7d8605084be00c569d19a7eceaff74bd36798aeab96cb00bf6f7aefb48e13500bfe8c7a8815da9200cf1ebe1a6c7e20e00cb5d8da06cc21bf00cd8b73b8dbc694f00c9cdab58608859800cbd810102ab808c00c7e8cf9a74793f200c9c9b03d84b01c300c57b2910a2f52aa00c70db4a8ce2730000c11982175a8d76200bdb445195e4465c00b707dd7d8957057⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨373,93483,0xc50de547609511900c515ed2eed099bd0000000000000000000c15e9a4fe19daa900c1957ca67930e870000000000000000000bb08daf4efe553800bbf36ad3334aea000cd124406488e5cc00c7ac009c28b22fe00cb6e585f8682b5700c713363139f753800c9a8538d15feae000c51b84aba4744ae00c7953e54a534d0800c1ba127a5f5a26f00c3fd1ccee6bea3900bd60987d63bd66e00bbd0f0ce38e32b600b366207150da0060000000000000000000c51466840f7127c00c51c71c211a16040000000000000000000c169eebc2ded0f000c1a0e5f603a49e60000000000000000000bb19c7fc32fcfdd00bd057c0c774725d00cf38de294af4a6300c7b4f66e20c411a00cda1e83fb8694b100c7190a09813496800cbe40c8f897f2e800c5220b84ec532b000c9ce47c27f1567900c1c5890b14f0b3400c722626272d454600bd6c8d10590fd5300bf0930995faa72500b36453a720167ed⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94440,0xc1451efcef0ed14000000000000000000000000000000000000bdcd0acee2bcdf4000000000000000000000000000000000000b7baab0da28925300c945fbed7131f6d00c3fa8e282f1dd2d00c7afd326c6788bc00c343609c3978c0400c5f237091568f6000c14c903cdf8263b00c3df04e36ab97fb00bf032429b9a8af400c134b3279c98ee600b97a9f903da0b9800b915946b156cd0c00af6dcfb2a945216000000000000000000000000000000000000c1555cb70121bd4000000000000000000000000000000000000bdec121349b2f37000000000000000000000000000000000000b7ff1881ec456ff00cb73dd8ab48887200c507d647e9b05fd00c9ec9a56d397b3500c3517c84417c5ee00c91c2b2c0a5a31f00c15ce986adca3be00c7113845c66b75d00bf12f912606b55200c36025fec7db54c00b9a22b9d3b328ee00bb3ca5f6c7c8c9700afdbdacf59ead8d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨916,94717,0xc7b4e68242582ab00c13d3a63092829100c7208283d23116500bf95a597743f59100c54b4ad41bcd0d300bda29df013ad73e00c33a51a11b1c12e00bb41a0995ee415a00bf83ccae0c6df5500b5b2246fd1d5dd000b74bea4a18fb18500abed8a419d74d18⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨526,100261,0xbb08aacbeac0fe700bb1121195bb3b9000bb16afdd550fbe100b742c761a5efaa400b7747bb5945150000b790cddb92ff0d974afb31936b07c7a400b1b9e725c3b11d000b32332e18229ccd00c364a647660187900bde5941ba38043200c1bcc8089e1b36b00bd23b8a4eb5462500bfe1f711ba5a46100bb1a792f695e65e00bdaec2d1d18fea800b7a2c68abb2f21400b9f386047bfb18c00b34e30d084c86f900b1f33f51fd4063e00a9663252dd26b3f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨313,101164,0xb7452e4c25cff7d00b74e878ad1539010000000000000000000b3a486528ffca1700b3df8f00bf192d90000000000000000000ad4b8c359a505bd00af2f0ed10d42afa00bfb6523e846cf4700bb2585b4230516500bf0f6c54749674c00b95edb4efea0cb800bd2639704f407a900b7550a52e2b15ac00bb0c6c8800c142f00b5036ba5f4bf94e00b7508ffffa6c8f300afa7f7b400a3a1a00af3f9a1e2ddf37900a5b0baedb6ae764⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101231,0xb39bc5fe133d1ae000000000000000000000000000000000000b11eabf884971cc000000000000000000000000000000000000ab12439b848d33200bd0dbb2ce9e002900b7666ec7ac102aa00bb4e6989a2cf21100b5ad8f02d83674400b96c70537b327f600b3a49c3a328aae700b74f5e0af55808d00b13e8f66490b7ad00b3a646f0bc229d000abcc68876be6a7900ab7bc70fe4835a100a1d77176f4d35c9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨450,101476,0xb950f6fc7d8de2000b3bb61887edd83900b7a054beaeae51f00b30895e061917dd00b5c2650783403af00b1001f0836dc97800b395b768eb67ac800ad711c358dd711e00afe09c0bf6b6f8500a7bbf33d86dd29a00a7a431390837ba4009dc72e3ab585ec2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102686,0xad1b1f45cd2e96500ad242f6e73e139800ad2a233ed1d486200a94b560bcf7a9e800a97f87d4ec77eb000a99d4531e35c7a074a18fe5c22bc3dc700a3a9e5edb5b37c700a519a9bcc59c56800b5a5b2fa48d43d400b1111c73b4a76a500b500a77caa96c8000af4049acf6e933900b30f359cd27dc1200ad2e3168dca0b6400afd6824ee6b93ec00a9b0245cb41191400ad03f12c33650b200a543b76fdb14e0a00a3e482aec70e668009b47310465bb5f6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,103692,0xa9579573f81a7db00a96196a53a4edf70000000000000000000a5aa28ac217d4f800a5e78a362ed111700000000000000000009f47ccca6fcfe9c00a126c9b28220b5600b3005a3b392d44000ad4845a86859aaf00b135858dc5ddd6f00ab7e46f90c2c14000af4648f60677a9500a9688e6cda54f7000ad201cd3c04a3c100a7083393495152d00a95a57a2ca2995700a19c7583fe1aa5600a143b28658d2bfe0097a1638b4c6bbab⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨344,103855,0xa5ae4b77a2a17cd000000000000000000000000000000000000a3212c225872b220000000000000000000000000000000000009d1105b4ecccd6100af380f265d7717000a98cad350e8bc4d00ad78dfd565e60ee00a7cec17f443998e00ab8f3e0a52d06d100a5b7aea4528f76d00a9643fa11f4983400a3420bf1c0a506200a5b1d1069e51b30009dc398bf4aff065009d843e68e3af0960093cf7d27bce071b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104056,0xab8160f247e32f200a5e5739fcdd42ba00a9d037c057924ab00a51a4ffaf373c2a00a7e91778ee88c0c00a309e5f57b2937700a5acdc9099714ee009f74b196b60fa6f00a1ef89bb68735920099bc62a0c5846d70099b21ee1ad1ddce008fca7705fc8e6f9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,105125,0x9f25b29621e333f009f2f1b505fcad98009f35494c1b64a71009b51d222bfe2c79009b8685a4fe39ed7009ba48cec111dfc97493988dc3a0316bd0095aecc5bb28eda100971c2e31505170700a7de20ee89b475f00a328dd87f617dc800a71c477738b1a5b00a154125046ae8e300a52579962de444d009f397f178977b5d00a1f226ccc5632be009bb79afe2c995ce009f0f1877ef7c9e9009746467186944380095fd8311abf5ba2008d4c51ccb873031⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105933,0x9b6602bc07be094009b7064524193e8d000000000000000000097b611f6d9498f60097f44f20f8f243300000000000000000009153800bcab250f00932ced00f1c406200a5219cf9f5cf3c4009f6409eec2d618800a3566a22552320c009d9611f8a29ff0500a161be44d4cd6cc009b779f41db50ee0009f32b5d005171cb00990ede181ad30f5009b6bb1f9f857a5e0093a32282731fa4f00935813e5d6313c90089ad36fe50b6cdd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,105911,0x97c322eb8282cec000000000000000000000000000000000000952b5ee2bf854390000000000000000000000000000000000008f1c4af5b6f912400a160d19c7e52b13009baf1cf7984011d009fa202a0599ac290099ed85c13bde6c8009db2da8a12a4a170097cce692de82a12009b7db5753ed72d400954cdb197a46f840097cafb2c238f909008fd04b72525501e008fa070e2fa5d7fe0085e206dd1ad4df4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105988,0x9db53957ad3b2fe009908fcb027de901009d02a533a17dcfd00972ed03f3bd2bb3009b0bf22c6b06c8f009518b9504265dfe0097cee134b1b136d009184bbea7494a330095089d38e044bbb008bd0be98027a5de008bd565454f0284d0081be3ad9976976b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106662,0x913bb233a825bf800914534ccb2a85a600914b8d871d2b3a6008d6f81ce0025c8b008da4869b396a414008dc27f97735427c0085b1be6f8ba66570087e4a3972870e9100893565c2cab3505009b0cbfc14414b50009544ed5c5bc71fe00993b233c652587800936f26c40d29a8f0097419f20065997200914fc17943366f200950e9439cf8c537008dd555b09592ca500912714a7b5dd69300895ff1004f7bed80087fa20193193235007f49188559e8096⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106912,0x8d84ebf184a70cc008d8fa9fe7a4fdf2000000000000000000089e3a1c300f962a008b11e4e6745699b0000000000000000000836ac73d69f277b008557b3b718e634400974236c5a8266e20091852f4fea5d4b3009579c9044d477e5008fb86f8e5bf5522009384518790a9711008d97081a636956800915007264d953a2008b26e6f21f504cc008d915502ac827f30085d18a8f056517400855c45daefdc75c007bb1a07cba5f84a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106320,0x89dd21a6a719899000000000000000000000000000000000000873c1afa83f5b0f0000000000000000000000000000000000007ffa9cd12faa05200937b5bc8e1885ab008dca880318cd7790091bf38b6c384316008d053feffb29035008fcfc372134650b0089e735c0d4f49e3008d9603d639a07a000875f1783392bd690089e58ec67ed82c00081dacaada89be300081286f45464d00a007391e1f4640605c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106180,0x8fb44627479d197008b077f427318aee008f00e7e1dea03c200892b93183745fe3008d0843034e8dbee008712d0f79682a890089c1bf91e63b8330083706282be5c4b00085e614f3cef4ed1007d3a60541e1610e0079291085a335fe4006d03fd6098850da⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107471,0x83050e7de2310ff008311c34cd89a63d008318f50d06252c9007de83b3080131f4007f32df5a24e45ca007f51c4d36228baf007396f49cedcb53a0077dfa60ed2a5e7e00794775bc9eee9ab008beb87f7c9e19ed0087275abd217376e008b1c2e8f35fedcc00854803f93600d0900891967e83847eaa00831ddbfb80ebae30085bc9b671ca885d007f6549a66c5e4b0008191e4aa6a9f69100797b44fe01c7b71006ff7edb44103e5900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109466,0x7f0b40bc361ad51007f16e3ab9a31dcf000000000000000000079f649b8b5c1c1d007b39b3687c455b300000000000000000006f32894128052d10073ee994587f2e0b008905d77b7fae1a50083383e537746d22008728c70232927a80081533516cfbf76200851f0500c5f7158007f1e9ddbe5102670081c018537444e50007b604ad346280db007db27b4e070ae9500758778869c964980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110768,0x7b13076b68787300000000000000000000000000000000000007717bd239c36dd30000000000000000000000000000000000006b3c172b206651f00850c25831061806007f3e28505a71b7e00832c67dc263c62f007d5581dc396708300811f1ee3555b092007b1c67d2550268d007dbce717d21716a00775252001ddabc20079b1856262e86e0007127a4054c647790000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111785,0x810bc05d5e3afd7007b3c7315db96263007f28a97825dd5f700794f434910fda4e007d162864c04e9d200770f2332349665f00799d0f9bd927fea00731e86bf4f961190075618a09c5ae343006779e10219581770000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30208858983946882739570576088464411399797633034114330546732608

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

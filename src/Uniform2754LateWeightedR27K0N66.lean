import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,27⟩
def factors := Factors.ofNum 4265 5142 4425

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨48,65538,0xd5d37f0d129313d00d5d43d7086ff2d60000000000000000000d72e9370ec5f0ba00d731277cf155c4c0000000000000000000d750d335272797b00d764a30aa3eddab00d910473e089924600d5089734136103000d96b6eedd0af2a200d56150e2ead4c5900d9e49db675e192000d5d4bf26643550900db424b5ae8fd59800d732ca5486f398d00dba4f60838c358800d770c30bd0076ad00dbc2f07e8b4f69600d30660f9bb197740000000000000000000d720b61f3c9924100d7212da049bcbe70000000000000000000d7757078033e74c00d778ad1299f9af60000000000000000000d79e2a7b060d91500d7b70983a790f5b00d574eac9413216400d5470207d5f8f8400d5f1b88b030616300d5b48fb5e0fb3bc00d74bb2c928318ec00d7217f0b2106a9900d7b89ab4360199600d77abadffd6cb1800d91dda3f768e6cf00d7c64231204d8d100d91ec204980ee1500d31a683e6fa9c67⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,65538,0xd736dffa08f4c6b000000000000000000000000000000000000d7177d5361f1a99000000000000000000000000000000000000d51820eec0934f100db33e1ef9b9554600d71b0e3882618c500db4eec7ffff303e00d731f69139c255500db5e80ec676019500d737d51f0f0078000db54d8ffe5a6ec400d71bccf340a3f1800db0e99a6a50808a00d5430d730be080400d73d212365022ba00cf7f5a240740044000000000000000000000000000000000000d77fed726d888a2000000000000000000000000000000000000d758b8dfb2a8734000000000000000000000000000000000000d555e6fd748455f00d7aabd99693d92100d75dd828c3248e700d7d0d63c032669e00d77a12c759d7e4500d7e732796f066af00d7812131c7ff77d00d7dadef5562e11500d75e225504d982500d77848a36eb9bd300d58bc9a8088c5d800d3a3dc2198e682600cfc94bcf2bba950⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,68838,0xd7c6a8cfa29bfec00d762698748ab97500d7a7a56b5dab48300d74482ead42032100d7709b4ae4b401000d70bc2d27cfcc6400d71fa4d4834506600d574d596a393c0f00d55a948dfb3f98100d3361547bccab2200d116e5eb0e95b4d00cb90ef73c4961b6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,75796,0xd5058230d2f978200d50a3efddb6783c00d50d5b864ab97f300d30e6a25c624b6700d328c6727d9098500d337cb894c1378b00cbf9f017024751c00cf2f56fc54a701b00cf8f5405e7e6d0200db0fd5ed0d131bd00d5cc44eb54d9e2f00d9c7318b2cb428600d579b50e74b3cc100d95d58ddea448c200d50f7a3277d29b600d7d5b94af346e9400d341537df201f4000d5d2be0c2c36f9e00cfca12ed2d4582f00cfb4edea10ea86900c7245ec5d966fa700d503b5319f1f4f300d50871fea78d5ad00d50b8e8716df56300d30c07026341cbb00d326634f1aadad800d3356865e9308e000cbe73e42743146b00cf2aaa8731217ef00cf8aa790c4614d600d77eea108b32f6200d5c9712fc87bb0100d741ccc10f0203900d5775aab33b199200d5ef61c22c915f000d50dad3343f872700d54e8697bfb999200d33ef05a8f1f09500d34d81a766830e200cfc5667809c000400cd23acc43c55dae00c7143ca6f32d92f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨503,80754,0xd1c57832107f06200d1cd52fdc1dc6610000000000000000000cfb253a34328e5800cfd997277a8c0920000000000000000000c99a700c6a7ef1200cb9a6191c86052d00d9172a4e8a3bc7800d3cdb7070745bed00d7b5cce3471bee400d361be187cc4f5300d737ad5672e18ef00d1d2c13e7c57b8900d581a316314856600cff378cd3e74b6e00d35853fe8b8d3ec00cd1feeb5222093200cb9c3eb2629d9e700c36d91f3c1179500000000000000000000d1be57e964b820d00d1c6280bfe518580000000000000000000cfa9043b9c39d9b00cfd016c10b418b60000000000000000000c9778624dc293b600cb877c16831e35400d58af5ce4b6c08f00d3c7b24d8644daf00d53700342485cae00d35ce468262a43200d3bc1a0ba3f776100d1cb8f0968c1b4e00d314040c8444be100cfe9d94f9bf04b300cfeedd7273e6cf700cd160b31ff29b1c00c91e70fe688f7a100c32c699e9886087⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,84297,0xcf61abf67657101000000000000000000000000000000000000cd42d4b152d9786000000000000000000000000000000000000c76554e987d63cb00d5e93c4013efc6800d18e16ccdfca33c00d56eb345ebe985200d1229e34dabfe4400d3eda0760a1b91700cf66cdd3bef326500d31c20ba953a95c00cd5bf92b73da8d500cfc509f91e4f34300c939bfa0f8b2ed400c90180828178a7a00bf7fd1a0008acdb000000000000000000000000000000000000cf578dbba67c140000000000000000000000000000000000000cd3601538f23525000000000000000000000000000000000000c73a1fe93582c9d00d35b19bd29af21700d1854145eff44cb00d305625048d42e400d11b988f86b999b00d16103dbe9506c900cf5c9f1bfc6e65a00cf98a026bddc36800cd4ed796ef4d46400cd47ad321327d0a00c921b0020595e9e00c5682e503c1513700bf310ba3b6f4eee⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,87371,0xd10fac75404f8ef00cf27e126332aa7800cf89fd0a91807e300cd9c63c7456467f00cdf98f0247227f600cbd993ae89e343d00cd1037661dc007e00c99518a4c97371e00c981e381b73b59100c3fcd7df20da0cf00c1a58d3cbf3732600bb0660f25e799c5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨288,90444,0xc9136fc330f0de300c91bd0c9f4e5cb100c9215194b5b8a2000c564dac5985310200c59e2340c0e351400c5bec6dfcbc1d3282bda96084b4faaec00bfe7a20066e71b800c142930d7f02a0b00d1025a69db7e25300cb98abec9fd1d9300cf65048f37424b800cb106d2a0a242fa00cdad34ab01e2bf400c9251161a70eed800cba3df8511257c900c5d37d0d450f62900c7f85703cd17dc500c172c665742887100bfd2926a8fc97b400b78a411499fb5b300c9141e87b1a815000c91c7f8e759d01f00c9220059366fd8f00c5661d01fbf885f00c59f657d2488c7100c5c0091c2f6748e82bdb0f5988909cf600bfea2560ce0121900c143d4bdb28fa3e00cf4af656d86145700cb998791efc860400cdcc28f0ce50a1600cb11017f709700300cd1603343fe615200c925c02627c624600cb12b76f265a2df00c5d4bf49a8b4d8500c751771f8573dfd00c1740815a7b58a200bf351dee264b4a200b78e1576b568f2b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨377,92756,0xc5500cc0804365e00c5599da282e10c00000000000000000000c1c6f5e7a5ae9c600c304e415f9afbcc0000000000000000000bb75fcc2cfa38c100bd571bf19ee1a1f00cd49d667f430f6900c902342fa98561100cbbcba3846c85cb00c74fa7962d9578600cb053a16f521f0c00c56045f7410196000c7fdcee6b0fb9be00c31b2450555405300c54d2657c5b078b00bdddee7b11eb30400bd53572f92895da00b5136e3bc1686e20000000000000000000c558baa8902c47800c5624f9531b7f530000000000000000000c1d65d92504ed6200c30ca4d6092977a0000000000000000000bb8baa22fef226b00bd67c36df586a3300cf73f3f85a2ef6f00c908124676cd18c00cdf5833f565211c00c75757502e5785d00cd2694f1c38eb6400c568faaad12f94400cb1f73a0e2da5e300c322ed42b969c4600c777b02d1abe71100bdeed29b8965b7000bf7eab61758f47c00b50ec48905d95eb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨803,93614,0xc1a290f929ecadc000000000000000000000000000000000000bf343cbc62b104d000000000000000000000000000000000000b941bc6815f108400c994a543f9a75e200c53b8e72cb0d47200c90ed12c366ff8a00c397b4e506fc5ff00c73d405489b61ed00c1aba925add5dbb00c537be73a939c5c00bf57cc0cbbd9c4f00c1a07aba316f5d700bb0a904eb621b0000b9a8d95812d92ff00b1226dc6681faaa000000000000000000000000000000000000c1b91ca13439fac000000000000000000000000000000000000bf4a5329f80f856000000000000000000000000000000000000b973be6a0b83af700cbc8501e1797ecc00c549d7b15fcf01000cb3165818ba364b00c3aafaff77102be00c965c27b550b8fd00c1c2596a34a6b8e00c75f8c950de556200bf6e5010ae943c000c3d5a865d79f45c00bb27deb9da73a8a00bbdf189881c14b400b17b387b605f13d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨890,93840,0xc9153310b24752100c19b08d24a0198d00c7721b16063b88a00c10a22d24546da300c5afb2249c69c2200bf18705c32144ff00c3a2cc1aec809e800bbbe39a38260e0300c10c2f0c0ec06a100b7445266990dc7800b9043b56dda6b3100ada01d3dabbdab5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨532,99012,0xbb6de9d49ccd65000bb791de3089551c00bb80798b51b355600b7d26785da540c700b90b68aada9161100b91ee63ba28640782b156458318c065e00b355338604fd1b100b3bdbd5e3286e5e00c3d4c6636b1076b00bf415e076787bcc00c3288aac70a348900bd88624d214454a00c147ccdc58e6d4c00bb857cde0b7f0fc00bf2d3a146ab0a2c00b92b446ead26ffc00bb6e781aebf490100b3fdb7d6e89c4ca00b393913d8cb6b8800ab3638d2312bbea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,99929,0xb7d3a9701b36ec600b7e065c50a648530000000000000000000b53bf39562eb95900b5657741a47d22c0000000000000000000af0ef57925bda7000afe37e60e30d9a600c12c1e57b1055fe00bb94ae95c87c20d00bf78f151df2a4ed00b9eb5d7fe569cc200bda094dcacf851000b7e9430b55c577f00bb86182bff4e3a600b581101fec529ae00b7fdb872912497e00b14ce17796d1b1400b10e0fa22be007800a7831cc1f9c2a37⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100035,0xb533713dd0a29ab000000000000000000000000000000000000b1bd260f2e2d4fe000000000000000000000000000000000000abd0feab8261b0d00bd80d9b1363c7c700b90158a808dcd4600bbe3a269146c41b00b739140baa59c1200bb0c6a8ca6738cf00b539a7e95f0965100b7fa248fe4f9a5800b1eb06ff174067900b54ad38f08067aa00ad79ef7da4ea53d00ad54bac842c3c8d00a3bc1564af31638⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,100331,0xb9f4c5e8e8b6b9400b54b7d7590dbe0500b93967811fb06bb00b39161113b17cef00b759253838f5e5e00b18d67af765cf8100b53e9d8c660858f00af28fa0e34636da00b189504fdf9b73f00a984835beb97d9b00a98ebb5cf4cc4ee009fceff178e4a466⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,101522,0xadcc8212fa6dde400adda9219573f8ed00ade3ce7e0a2423400ab1a936b8b820ef00ab4491fa0fdaeeb00ab5c7f7f523def482a382f2d48bd8e5900a58920dad10efe500a700b29a10bd21200b746ae45780510e00b1a9e57121864ff00b592ffedcea6cda00affb06bc2f76f9900b3b20a805c0512c00adea1956737725b00b183070b5b1331d00ab6bae8874f65fd00adc2701a9b8fde700a7257ff6f64d53a00a5e5856800896a7009d62e66708de197⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,102447,0xab248fe920aaf1600ab2c91b1e25c5a30000000000000000000a77e20168cd81cc00a7b0cb00da20ddc0000000000000000000a1477145b0c431e00a31e427388a847d00b39e99a8954886900af0b4ed37bcbb9800b1fbc38bb998a7700ad3c4f006efb3cd00b1111ccbc299c2b00ab322458361f5e100adf05a47987707000a7d27bdfa8426ca00ab394582f95dc0200a3872930d6602d500a353e9420f3f1bf0099d8a74bb4e4704⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,102526,0xa77fc082d166c38000000000000000000000000000000000000a50eed056b9d82d0000000000000000000000000000000000009f1f71e525bf79200b1081289128335c00ab521d24ca69f8300af43c24a0d63aa600a991279d62d68ba00ad5e50462421e9b00a7878abfc9329be00ab41e1b5676c5a100a52ad5902b2d0ca00a79b526a86b2c59009fc890a2186b0d1009fb85fb42a4c5c5009717320a4c93e5e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102656,0xad55c166cc1969100a7b1d18f6c94bb200aba23849dd06c6b00a700c9c082dda6f00a9c289b9ae576ec00a3f1ad2111de88b00a797c02643f5d6200a16dd51fad7ec2400a3f1acac137ec2e009be601fcd1ed721009d06331b2cff2cd0093166fe7017d242⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103292,0xa11793a98e3cacf00a12001ba9385a1500a125a1e9f4f3581009d514898dfed3bf009d832dc869cf4c7009d9f62ba8bf9f78009541ce9309dc8c80097b8ebec98c70f90099229b96e25f93200a9a85d1bf363e7000a50c39c9747760c00a900d242fd0102d00a33941fc6b3e10500a70f8406f689ff200a1295ba649a598b00a3db7a0dc6d58ad009db11cbdf8ba6dd00a10f320bb579b7700994f1921c88f4d800977c73d97f0646c008b5a77ef83b68e0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103924,0x9d42b4bf261372c009d4c38f09c1eef10000000000000000000998b75007cba9650099c72e1558020850000000000000000000911fb28d68529630093d0836f1df7bb300a5ea9faaa33428b00a134f35e62dbb9d00a5273b2690cb665009f66f465cd9769d00a337026a66b5f85009d52bfd39da394100a1128fa7e183fdf0099ee4f517eba090009d44d0c8a2f73c8009561b4468155ec8008fe13182d991bf40083cc5a28106ace6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104229,0x99741561af2276700000000000000000000000000000000000095d261065ac0acf0000000000000000000000000000000000008d22410295a92be00a318489f7eec00c009d6088c71a8b21200a150027ebd6f19f009b97d04a5d30202009f5f99f592edf8100997cb044a0467f9009d3152fcfc8710500970872362b6bc84009954ea0f080e93e00910fec8200e31200087aac5e04bb5d8f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105196,0x9f3a2e7f85d3e6c009989a5bace26f90009d73b38559f8e140097bfd5a6cf04433009b7ab5816589cbf0095919e2455b88ef009935a0ec94e38a50091eb52300593d9a00952293577199da300895153f296a169f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107722,0x9153124e47b8bb2009165a3f982671e2009170278472dc3e9008bfa18ae54fc474008d50bf8341e449e008d79f482e895ab8007fa0d103a92cb470083fdb43416fe13100855ce2b2af07b89009b4eb54befce26200959f2f4c9ac198100997f91fbe94548b0093c6119410d56900097700af68842ad5009177517ae0d300b00950bd00dd00143c008d93fcdc49c3c4d008f635ab16c2c1740085947a4334242890000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111088,0x8d2bff5655971a1008d3be535a0ff11400000000000000000008799f8ca6b9668e00891a5a984daf17a00000000000000000007b39f6bd97c69ef008106cb9df88d7600097465ab5e8d359e00918f84309a2c87d0095694e5ff6cf608008fa42123c8b531300934b2308ebed605008d466eeeee23b96008fcdca4dddb5156008949fe095e5e6b2008b4a9deb79dfc470081a115abc6b058b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113752,0x890787ff401bba500000000000000000000000000000000000083873e3fbe01d3f0000000000000000000000000000000000007743bfebe7b7ac90093284994012329a008d66fc5975433c800913ffe11beb6058008b6f7494405a6e8008f1cde3ff6e1de90089132ef42fccb62008b84ab898260f9c0085067e5515764950087266833c5c6c1b007d3a2a74ab061130000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115677,0x8f00408562a994a00893430f0f1614f6008d0fbdfa9c88ed60087350c5899aa6eb0089d7cbfa3b9a7db0083be81c4c6151af008735dd4d0602b18007f72ba520dd82e60081be7f2f4f1cd3d007383090b1f4b0b70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 153037645202654205411721604542351280682776396929845637163467743432

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

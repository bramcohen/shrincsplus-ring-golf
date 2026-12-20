import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,26⟩
def factors := Factors.ofNum 4251 5054 4398

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33d7521f786b4c00d33d7521f786b4c0000000000000000000d53d7521f786b4c00d53d7521f786b4c0000000000000000000d73d7521f786b4c00d73d7521f786b4c00cf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨41,65538,0xd5d87bfc880bf3f000000000000000000000000000000000000d734289f5679a08000000000000000000000000000000000000d7695a7b8d381a500d912ad61184446900d50aea22b2d306c00d96ea648ab6ee9e00d5646f508eb71ec00d9e8fd706f26dd300d5d8fdb2654217100db4562a5dec784200d735cb76ec1774a00dba9cb43061def700d7757a7cb951aa700dbcc45ff5987f2300d32b12db4c0ce77000000000000000000000000000000000000d71e54ce0fef813000000000000000000000000000000000000d7753f85a2a4a22000000000000000000000000000000000000d7b46cce410ca3300d571c3cbdf6ea9500d543b2af39df0ca00d5ed883d16b083a00d5b029e6988e9df00d748f72a6e2cff900d71ea4d4331917800d7b539773967edb00d77744536460c0300d91c3691d4ff90400d7c362cbb356ade00d92021e3040c4af00d33df452eef82ee⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨124,65538,0xd79ef00be41150e00d756275fe9d10a200d7c45d6b3460bd500d77232ae88b9d2400d7dafc422e80e8200d779f6ac08c35b500d7d0ec096a99ebd00d7597dcbd2e448900d774cdd299ae4ff00d58ef261942479c00d3c4feab0dd21c500d100e99750d1bc4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨416,68685,0xd701df6001c6ed000d705375a1df441d00d70769888172b7200d542caf1b52c32500d55b38563763f3200d569236f40981f600cfd0fb82e45b85500d1cc07a0267763f00d323c36775980f900db8eda15f9afa3800d75da138e052bc800db72f8212b678e600d74089e68f76cc700db421a45082a0b100d708e88b23d41a900d9f43a4fbc1b5fb00d571f872dc4fe3100d92cfaca479cc8d00d3498dc8170511300d3ed17b62e11abd00cb081c81b081b1d00d5ffcef54f5e53a00d7033f74c3dc7e900d70571a3275af4000d53fc29e1b69b6700d55830029da177600d5661b1ba6d5a3a00cfc24f03e99ed0600d1c4b160a91909600d3201847b6e8e2400d912434afddc93700d75b2f724c48be100d7ff9d269e87f6800d73e44caca773be00d7bd5906d8e2d4000d706f0a5c9bc57700d75afe5aaf7831400d56ef01f428d67300d5a18dc0e327c9e00d345e2a85855e3f00d13c1ac6db8344600c9ed76247051059⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨650,75621,0xd50b6273133b17c00d50f0105cd48ddc0000000000000000000d3240298d8c69a100d33918c7af3d1e50000000000000000000cd5b20bf7bacaa200cf3c494989131b200db0e2dde62ff48400d5c9e77f0a3c2e500d9c6280c072b04c00d57977a3f5b59d300d95eeaeb73452cc00d5117f755b5fe2c00d7dd4298e093a6100d346ecdcc1e06b600d5df81db9c8fbcb00cfad50c0127bfb100cf617258b05822f00c7445cecf0d33c70000000000000000000d506b419ab264c700d50a4cd8de432c50000000000000000000d31d3a91f6bd27b00d33231a246ebf190000000000000000000cd3dc70f73ec75700cf2c7b2d627eed600d775ffd9f796e9200d5c32226008baa200d73b79ff43e5afe00d5739de7977ca6f00d5e8d7da169fe2a00d50cc750417d50200d54dc23012bd19000d33ff1f8143c04100d3500b65a617ed700cf9cd19b65f2d5900cbddacc0fc40d8b00c70038813458aa5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨500,80710,0xd1d0346c55a6949000000000000000000000000000000000000cfccb93395408fe000000000000000000000000000000000000cb2a905dd5c435700d919e027b9418b600d3d27c5fc0ae93c00d7ba6a415d9494f00d36580729fce98b00d73a5dabacacfd900d1d5daecf0e17a800d580e68536f81f000cfeab7d5228225d00d34b680e82c37ae00cbec5003936c5f600cbba7e297ad680600c356236232bb0dc000000000000000000000000000000000000d1c1255a54514d1000000000000000000000000000000000000cfb82b52ab450e7000000000000000000000000000000000000cb042060253dce600d587ec951dbde7500d3c6b13a5eb0f2900d534e5131d3e21100d35baa32bcb442000d3b86465a081e0600d1c6b6a933a90a500d30f00506c40d4d00cfd5bb4b672bb8d00cfd4c943c06f32d00cbc1d573b678e1f00c92e1a11bc9011600c3099e0614b0399⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨397,84897,0xd357bce468a77ad00d17ffd1340e7a9900d30102825455a7200d114657bb18c0da00d156632f849853200cf4b691ce7a969d00cf818e7188fdeb700cd2c2a06897a8a100cd22c6c30430f5f00c7a6c2586af1cf600c56b7fa85cf0d1800bde7854faa9d0b0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨270,88621,0xcb98d1a941b6c8500cba48bda8b9749200cbac3f9b9def52c00c91835e9487543400c942a7d9e88983b00c95ad71d942d38890c175f6f64ae416c00c39de0dbb9c775b00c5105f8b813feb700d3658daeb7f4a7b00cf1d2305b82a08b00d1f9240b0ce990100cd8568a3df338ee00d1386105b59489700cbb17ef3679fc6000cf3d06eeba3660800c96a2fdeb0997d000cb955290eb2d90a00c5386b5e01eae2a00c3a76ff4777f1a200bb78da44ba6b8ae00cb99d507fd6c55100cba58f39474cd5d00cbad42fa59a4df700c9192ed601e61e600c943a0c6a1fa5ed00c95bd00a4d9e13990c17c4a586ab5dbb00c39fff27e64e90d00c5116eb1978379200d1c506148ccacb800cf1dbdf5dd8207200d141e22d1468b8c00cd863ea1d1137f000cf900cdbd96cbb500cbb28252235552c00cd99d6b1e0ccbd000c96b28cb6a0a58200cb0b31c933cf3cc00c5397a84182e70400c314decf3fe78f100bb7c6867e06f430⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨386,91273,0xc9055a399a6a6b400c90c50fa0d41b820000000000000000000c57510303a264ee00c5a7d7876b8dac40000000000000000000bf4996bac14db8d00c12b1179c18adc800cfe395518af586c00cb7d1517a95b58800cf4beae66d2413500c9f95145753703500cd8f6a7aca7bfef00c91128b1687afc500cb925a21d4f158f00c5c99eaa68c186800c9145f4f574651900c19be7e685c90ca00c135ac04f994efa00b90947e927771d60000000000000000000c90666a012e31fc00c90d60604159ac20000000000000000000c5765dc59781e4b00c5a93911a0633cf0000000000000000000bf475ef36183fad00c12b17e8fbddd9900cf32fd6875d08ab00cb7eae6cb89b8a600cda7e803592bad100c9fb62de6c9dd5400cd001de4ea7c27e00c9123a22a9b3c1b00cb03dc19385639200c5cb0cde80dac0300c768d778389dff500c19c2172ed99dc600bf982d863b727b400b7e0c124bb500ac⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨472,92329,0xc55329456ed32d0000000000000000000000000000000000000c304eb8c52e98ab000000000000000000000000000000000000bd2489c73a5329600cd3796d76e7af9100c7e8ccda9fe2eda00cba7ad8f47d32e600c7415370f7fdb4f00c9faf405b2d699500c55a0b8e5ad069f00c9000a765165e7f00c320a3489a65b0b00c5643894f3a5b1400bddb19fb57fa46800bd96eff18b2c53d00b538ca04d1b2a67000000000000000000000000000000000000c55c5abee76b395000000000000000000000000000000000000c30ce5b84292071000000000000000000000000000000000000bd32156c04e022500cf5c070b3ff67aa00c7f57570495ae5000cdd9396b394970d00c7498ff6769985700cd1b1e778eb849000c5634273539511c00cb1dfbaf878ac2d00c328ad1ab48614d00c78de0f2dee3e1900bde9b7aced411dd00bfc686a0da62d2b00b52ea5726221185⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨933,92688,0xcbb9de30391373b00c544fc0f547c79400cb2b1e85334a50e00c3a9e4769ce8cd700c9638baae140c8f00c1c87e27885a81000c761ab50dc1f7f900bf732a88bd01d4700c3d7020d2f222bf00bb157404d92419100bd09fe99e765c0300b18ea9240184fc8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨600,97920,0xbf2f1a553ab6d8c00bf3821b40d5cca200bf3e0fbecbda6ae00bb8c92cbe89217300bbc51b262f5d90800bbe5514c5a5027900b52f8c467a3e08c00b73001d4b1c04d400b7892517dc6cc2400c774a600296094400c301e49b06682e700c5dd2a852e5758a00c13ef181066d9ac00c50ba8f950796fa00bf4219fa24d6bb500c1f4dc44c870de900bbf9c2023efe8ed00bf390d811226f1100b7bfb2abf414c6900b77b6da7ef91bb800af3303d69d7be03⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨339,99004,0xbb8d61365aba4b000bb97d55663801e60000000000000000000b9141b58376279c00b936dbfbd0854650000000000000000000b1fb5852281c99c00b3bb7c3bcf99fb800c3ec3328f4f258600bf4e3191310927900c3384835cc7d47300bd9a4fead8b0a1a00c15db457581568800bb9f1b45e00478800bf4d1653a5c605d00b94df2aad83db2800bbbf3d1f030187000b52caec555c568700b5082f540aade9f00ab85a5b77105b7c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨391,99173,0xb90bfbbfabbfdc9000000000000000000000000000000000000b58ec9630564c75000000000000000000000000000000000000afbe789ffbfacc900c144607405ffc3500bbb4958f51919f300bf9b9df26bdf49c00bb0c67e08c6775e00bdced0d32836d6300b91130a672f7e9a00bbbbe7f067991a900b5b5c89c6702b7100b92a575e201654b00b16239dd62d187e00b154fef0205c65800a7cd3c50ef4020c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨459,99481,0xbdb1a7fb47cd73f00b920b9e9fa98a4b00bd1207c819e5bc400b761589650d942b00bb31c68f70963c200b563a56854ace6600b91f80a6c88888e00b3110160dd50ef600b56e4c6964c5a9200ad7b90ad813074600ad99fa00ece153600a3f099558e45a10⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨334,100644,0xb1a842a1031e77500b1b4d85df4c9f7900b1bd1c4ffb2fc9800af0ca73cb4d3ecb00af334207915abd300af49411c1faa46890a783894c15f3bc000a98757d78f4d3c700a9fcd7182399ef800bb22811e6f1a27f00b57cc57f8a5340000b969f16323dd22f00b3ca5b639066bff00b78b3f8ec66792f00b1c2bde4512262a00b567761668b8d1300af57366438dfc4500b1b1611d4f1bf0f00ab225fec6b0298900a9ef8e823b7d10f00a17a63af1960123⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨304,101568,0xaf14d638de25afa00af1c248e989e69e0000000000000000000ab7492858923da200aba3dcd4a3819650000000000000000000a54d62cf0c830c100a7215f49b4ebd1700b77b4797b27edbb00b1eb498b2e1e9e200b5d511c84be5eae00b125dd04d61778400b3ff7416fd1748c00af2139c80d4529000b1d95af31749ecf00abc34940210882700af336c916dd814300a7888aec5d8277500a761d2d4b8bafbe009dfd432656dba17⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨362,101697,0xab740ae6ccc66fd000000000000000000000000000000000000a90d367f69ddaf7000000000000000000000000000000000000a329e26d611c94100b3f0ff620368c3b00af3f5b4e9ac753400b3337562d2ecf0300ad7ec16ba6557b100b150cc7865a04c000ab7b4e6e32cae2800af3a74dbb3c2bec00a927aa7617bac1d00ab9b603e34664b400a3d3b945a48ed3700a3d7201a8e66f45009b32ba63dd02ed2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,101923,0xb14a72a655cdc3100aba497e1712096f00af97a3ecfbef04100a9f65da4a5d76ee00adbbedc24ee147c00a7ed700f2bc335700ab97915dd0af27e00a572290b2e96cc100a7fc943ed20f7bb009ffe99a3acc7cb200a11e89e30497dd3009737861af30a97d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102632,0xa529bb3c33c61ed00a53216ec0cc51e800a537aad76f3e54b00a17a66799ec214700a1ace2c49e2b2dd00a1c96d234f64c4e009b0f4061e688db4009d1ab8290a11c2f009d646a754ce0a8d00adb25425ff1fd5800a913a4467e654ec00ad096abccabf4ba00a7457e602a6c3b200ab1ccdd2d6ac97900a53b5c745c9b70c00a7fe21580751c1800a1db5cd60f98ca000a531c24ac19978a009d93285228c69b4009d4e618d53c3ef30093dc6671ff9c056⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102894,0xa1872c74df9b17e00a191117610de3f900000000000000000009f099f1ed2bd07f009f2940850c1df50000000000000000000097e0a0a87d859050099a759ad29f6bfa00ab161a7439303df00a5609d61eb6640900a953c2960d96d4000a3a0e01e07f406a00a76ef5899521dd900a197d7f8219a5ff00a551575f19ba204009f3df027a10fcd700a1b6a6572c5df63009b18194968240a10099e1b1ea9d7a51d009148b2e7625e6ce⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102356,0x9dfa8729725dd950000000000000000000000000000000000009b6b6f4cbf6e9c3000000000000000000000000000000000000955d6b8393b53ee00a75b62a98789af100a1b8b30233406a500a5aa7144b7441d900a10613c5ebfadbb00a3cff60cb1a96bb009f022644af39df500a1ae2e1beea0b73009b8f3c5230b5bf9009f15fbe25f7c70900972ed4983ed281a0095b824239df9a580089869b7ec7e8812⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102329,0xa3a3b586a8a4f41009f09f33fc2f975500a301082c010dae8009d3b21eaa1ce6a600a114d91ea66f809009b30a4f7a9cd930009df1fd5c2be0d4a0097b6a5c2ad4a47f009b22cd7c93129fa0091ba5adc6998234008f12f39c1e814e50083277b61438c7cc⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103692,0x972f2110064a11000973d36ecfe094fd0097453093c139222009333a19cb9bd12100937e5b9ecbd77b40093a325ae94b9baa008925e45dacf4726008d53595ccaf4749008dcea8f5614d199009feecc5ef966a2e009b37caa51a98f3f009f291b9c70037750099686e091e94cae009d33b6495fdbc6900974a9fb78ee19ce009b010333880567d0093ba638f41b20d20095fcaa8b9c95686008f0bc7c26a2d82f008712ceb5c68c56d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105718,0x9342a466b0dd04200934fe67525cc1fd00000000000000000008f49bd16d08ce6a008f95a5117a4191f000000000000000000083babe70e5f11e900895ded18ec673f0009d12bdcfac0a16800975775ae290eb54009b431534e9b16b4009583f9a4d86d48f0099466cb111a1872009358b5e6b6bdb4b00970ccdea3912698008fc47e190279ed500931978e700bc699008b148cb930d268e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107059,0x8f57308cba459ec0000000000000000000000000000000000008b772f1611e3e7b0000000000000000000000000000000000007fc88b2f29094a500992471191d343bf00936ba5ddb1b07e200975395aa8fd2c28009195697917aaa8900955278e84ca7e2a008f62321298cb64e0093136e9ce87b3d5008bbf965249db628008f1d2add3b4f7ed0085a2542534c184e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108195,0x952e68feeed8647008f765cb8dced65d00935aa60d031fc69008d9b0339ff183f1009151d98ac661da6008b5b3c7a27614de008f05f06832ff07c0087840f1668ae1ad0089d57f15640d54e007d10e4ccbef66da0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 62912465823880313578553051019341690673875636915578556455944145260

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

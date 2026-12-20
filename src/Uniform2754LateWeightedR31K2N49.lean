import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,31⟩
def factors := Factors.ofNum 4932 8418 5500

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨282,65538,0xd5ca2ef7b1b930d00d5caed5b26254a60000000000000000000d728082103feba900d72a9c2d08f573b0000000000000000000d746b14ac9f9b0200d75a812046bff3300d90af3f5135d4ab00d503747c529072f00d9645077c05c09300d55a719cf41852100d9daf9ecfa721f900d5cb6f11035b6d800db3b88dbf06e11100d72c3f049e9347d00db9a8c7f57e8e9000d766a12172d983600dbaf4d59dc31c1700d1726fcf195d0500000000000000000000d7d12bb1e212f5b00d7d1ef55f4e54ab0000000000000000000d92c5915730b52800d92eff570ce51a20000000000000000000d94a763be1d581600d95ed1fd325cfca00d72b481e84368ad00d707923bd6414df00d78f6e33144e35600d75fda92aa7bb6800d90a1c0f481228f00d7d2749fe685bc400d961148f215115e00d930adbcb51398f00d9c84c7c0cfdab800d96b47a066be01500d9bf708aafb3be600d3438f990fdf063⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨366,65538,0xd726796a9056468000000000000000000000000000000000000d7048ba71b85ac6000000000000000000000000000000000000d3dc2b92a2a319600db2691162be44af00d70eb5f1400492200db3f944070768cf00d723b8c8beada6000db4cb9623600df600d72769dda38720600db3ffed29c72b1d00d708c5f8579628000d9eb718a29afd7f00d5180dd0a47287b00d5a5f166c48830000cdb7ab61638fc9d000000000000000000000000000000000000d92aee8d13d4083000000000000000000000000000000000000d90831fd1ea9f60000000000000000000000000000000000000d5de4da231d0c3e00d94e3d4d67adc3000d913034dd5f8a2200d96b2121ec8ec2000d92849901de6f4100d97aaef8de4e07400d92be5a253bc6b200d96d2207dff69c400d90c8a2a3872a6000d917facf75fcc5200d71a47401fc475f00d3c87f41fafd24b00cfaf3f58c76a5f9⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨387,69295,0xd959b083d382a0e00d90d261fcf1b48d00d93f38a83bfd4c000d7e7b2c0933a91600d911921e85ed94100d78aa70b492536f00d79f2c50134951600d707c5b5d689a9000d5d4712db21d09200d381ace82967c9a00d1036a01c2dc65900cb40f9316a698f7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,76793,0xd565923e955d63500d56c8dca26c983e00d57123cc573388400d35976eebbfc5c200d37ec37cd5423dc00d394041fc1265f800cbf6f97cb4e77f900cf59b67fa9af1ca00cfd119f81a2ad1b00db894664386201300d74b728d8bd5d1b00db4406f397f5c9800d70b14a13b4b09300d9e55d7edd74bd000d57443a47245f5a00d939bf1f310753100d3a1808e8b75f1800d7210c2b4bc5e2b00d10d1588a1f264c00cf7af5ebd27e4ec00c7133a52578048e00d565ba4cc76690500d56cb5d858d2b0c00d5714bda893cb5300d359a9fc398045c00d37ef68a52c627500d394372d3eaa49100cbf868194e2ca3600cf5a1226d00065900cfd1759f407c1aa00d9c5ded36d69b0300d74b931029e45f500d9777ede694c8af00d70b2f5d29dc1c300d91a2f7cdaadfa700d5746bb2a44f22a00d76ecb535aac16a00d3a1b39c08f9db300d553ee38a3ce3ea00d10d435c351b09400cda3f30f75bce1200c714202db1d7f06⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨497,82070,0xd32124ce2bc26b900d3269c2d5a34cd50000000000000000000d1048ec901eed1600d11ed8aed348fd30000000000000000000c9985e3cd60f0dc00cbc1a29e4ac797f00d97b19693e64c2b00d537a0e44f2d48b00d923a49055b24b700d3d377320d5dfd000d7945507d48d7be00d32a648733896d800d5e20bd7d2a581a00d13036348675a6b00d3963d7b179ecc900cd44c11774c935800cb8b9f56eb880db00c351e0b33cc127e0000000000000000000d3214411b2da13700d326bbe7719ec360000000000000000000d10478da1408eb200d11ec4cbca296d90000000000000000000c9940a2bc8e2fb300cbbf94d0d0b539800d7b7888ddb218f300d537da360665e9500d753ada9a44c50700d3d3c348019cf4a00d5d873dae16b98300d32a849211c8ba800d51b18ebce543c700d130239def0847400d1dfb7cdfa5d56c00cd43c2d4398ce7500c9d1ad78344eb5000c32f4777d413f45⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨538,85575,0xcfaa3576ce0a8f8000000000000000000000000000000000000cd7266489c18567000000000000000000000000000000000000c75d85d93bae5b700d737e04776cdc7600d1f8849107d019000d5cb36837b1ac0b00d1691e7959cb08700d52dc4c244eabd700cfb0ef8af9f5df700d3509a18017a89e00cd9287651a26de300cfff1b63814f17c00c94c79a01acd51e00c7e019f2f15cd6000bf5464f54a0cf6d000000000000000000000000000000000000cfa9e1938b5f64f000000000000000000000000000000000000cd71254ea719a17000000000000000000000000000000000000c7533d9eb455ef500d56aa657133546400d1f8cb04ea37bc800d50c4fd4f372ccb00d1692b86876cd4500d361ddbcd30398400cfb09c54e8bc1a700d18d0978260dc2500cd9146c59fad65f00cf2f877b742fc3200c94731378b58e7700c718680960aa4a900bf2e828a4ae70c6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨542,88442,0xd30c50b3d12fee900cf6f5e486ef4ef900d17f13c25f197c300cdf8a8c2f57492f00cfe117c6520ba3500cd1bb8768197e8a00cdf6da259ac1ccd00c9d6570cd4f3c7800cb5223d4797a44f00c5109a9aa4b189000c32f7b6fbc3b4b900bb08c407cc1b59c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨423,91359,0xc93cef451f3077000c946f97250c7ccd00c94d9177091082d00c58abc266064eb300c5cd3e747ee28f000c5f323cfbb433e960bdac1ac09f5179200bffac8b4dd26d6400c151c74a6bf406d00d134ff8d4e3d71d00cbe6e897755e02d00cfa638ce22ead8e00cb40890fb42ab0100cdf3b63312a88b900c9520f8029cb36600cbde17a2998867300c70597f8e02c45e00c912d20573fb6a500c1856c77ddc7bdf00bfc9b22fd780cf100b76ab07d06a624b00c93fb77447d81f000c949c1a1796f74d00c95059a631b82ae00c58fc3901060cdb00c5d245de2ede71800c5f82b396b3f21060bdc810903ee093400c10221bc7e6eb8700c15684ac7bcf54100d10c4d57a7bf0f100cbea76fceb9d80b00cf70edfaa664f7f00cb42ec078a71a1e00cdb6efec5bcc69600c954d7af5272de700cba864938d8fb2000c7081badb82a37100c7f409a271d05ed00c18a29d9eda30b400bf9bcc096e8ec1e00b7780f0db0d7dd2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨496,93625,0xc57441c020c627c00c57f6a7dbe4522c0000000000000000000c1e29e59bc9a85b00c31750c997a09ca0000000000000000000bb56a3c94499dd600bd55d5ef88b9cd600cd7bc44668870cc00c9283751cae900e00cbfa891df540f6300c77c6321a6696c300cb24e4d99785ce000c5872fd02b83e8d00c9176646daf702400c330a6d86ea0ebd00c55ec9fbd38fc7c00bde4d04ac1eb6b500bd2a846b9e7439600b3c7e71f3f15a670000000000000000000c58446d5be96b3900c58f800b7a0de710000000000000000000c1ff2d90b73450c00c325cc0048486950000000000000000060bba1503029ee58a00bd7564afd73e1a400d1221041e70666900c932fd7bf40c1bd00cf82e38aa9bac6100c78a94cdb7123f900cdbf6bd6a406d6200c597509650da97600cbaaceac9cdcf4000c33f42ce79f3bd000c90bee361feee9700bf02a1e36e4bd5d00bfc802e8a5bd6ad00b50161739edd7b9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1083,94513,0xc1be539addbcb51000000000000000000000000000000000000bf3b4fec08f2852000000000000000000000000000000000000b91eb0620c7284800c9c09f5d32ef18400c55c8c3d595d3d300c928e9964dc027900c3bca78bba3126b00c75630a07cceea700c1c89fd45b655bf00c5488257b0359af00bf62dffd688206300c1a5afd9977a60400b9ff5f91eb8fa1100b96434a950bda0100afd536b758230bd000000000000000000000000000000000000c1e3f74d2c6d27c000000000000000000000000000000000000bf5f85dae099d4c000000000000000000000000000000000000b97cc0508ce44b000cd56a7b8a74f2e800c574a9cfdf56a6e00cbc58f532a2558600c3dd214b8573f3600cb055cd41453ea800c1ee8aae29821af00c7f5d39c139ce3200bf87f4f2431ba3700c54214f829fab0700bb2efa0a2f5e52f00bd101158f27355b00b15061a602f9951⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1180,94790,0xc990614f815b9d200c1c399dc3b935a600c908257fe762de200c1215eade71529200c72ec7c0c7e545300bf2becefcc78ddc00c51e487d83f815c00bbd0f43a856983d00c15da5cee43e86a00b74376bf28f467600b91b751b006157400ad66a6b928ac796⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨644,108949,0xbd095ae67572bf400bd129e84f8132ad00bd18b4218cc56a600b926fdc597fcf1400b956a75048e9bef00b971cf95ece1f9260b1631e9cd4fc5fa00b36f8af32e82ce300b3e81c2f4c332d600c5ce377e0e8a39400c123ea297d777eb00c5097bd02ccfc8700bf429779954ad7f00c307c62e7c0f2bc00bd1cd9524993fdd00bfb0d92300dc20e00b9830b3f88c66ec00bbcbccb52519ade00b518f2fb909884f00b38f5b4d06ce9c000a9f5f36d354f779⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨274,107232,0xb93483f9fe0e80200b93e2f9ea6e9a830000000000000000000b5702a1db7fc00000b5a79bc1e45ac410000000000000000000af01912ef28143c00afe366d0a8d9bcb00c1fc657297b434800bd3e4b81b0d652700c128c6bfca3071400bb6616c87426f5200bf2dcf80a6a204c00b944edfa2c4f72f00bd01d4d24471d6c00b5cc89b3cf0cb8b00b92bfdfb0bbc80b00b1585c29d624d5e00afdfd5ffffbcb1100a71c7a74f76bfea⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨310,106065,0xb5757c18e08d40f000000000000000000000000000000000000b1e3dd9515183fe000000000000000000000000000000000000ab95d28bbd2e4ec00bf21fecceaa5dc900b96a66627781a2600bd56be18dd70cb400b79d68b2992e50a00bb6261aaf48775300b57e2fd95792f4500b934232c5a1974400b30f3359b4caeb700b569f5e9ce6b47400ad629708a4c137500ad1335d9c32353e00a32836322e86583⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨410,105706,0xbb559be5e126a6100b5a855988a2ef0800b99492b3273b95f00b3e4afd529c4af300b7a15823bdf60a500b1bcfb0febf9d6400b56414bd5d3030800af2b97cb598f9fb00b1880125e8eae2000a93da589e4e7c5a00a9166ac32178b3a009f0a66b880611c7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨304,106711,0xadd3f37c6ed73d000ade3b27db59e18a00adee09f098c58f900a9faba5eb1fbae400ab27ba7267a2a8800ab3fddeddf55e2360a1f4e21a84f22b800a523375b85586fe00a5858bc7048607500b7965b53160b10f00b1f1dad8e42c32c00b5db0e55f2bb31e00b117d83c451c08a00b3df1858ac0a27e00adf515a1030cca300b188ec6752f089500ab4f2f35025d32f00ad8f3977b9310a900a5c1b982058e18b00a52baae5807db31009b6103e5dfedd51⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,107704,0xab0ee613657c11500ab17501928871550000000000000000000a735eaf9c680adb00a7667d88619871800000000000000000009f8cab5486dd4ad00a18165aa40b69d600b3d743e8216e91b00af1d7a87942147100b31153e5dc7c67400ad3ebf158ca4da200b112fd0dc8e933400ab1d2d5fad49d3a00adcb48678b570eb00a786dd852c92d3100a9fea0e6ebb8e0600a3139e5befa7f7000a17ac25e50c53c90097acf8480189196⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨289,107882,0xa743fdab57b45b5000000000000000000000000000000000000a39358b5e420f920000000000000000000000000000000000009d407c68fd88bb500b1117e32bc327e600ab48f76a920a66f00af3d4b5210f020500a96fecd4c91465800ad40cc945ea523000a74b99f10eafd5500ab0ee57ada723d600a3c5fc516cc1d2c00a7321e0b670a350009f1c774e9776fcc009dc3ad8106bfe7b0093cfdd820411d2d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨383,108051,0xad41096ca2343d600a77f3b8ef2994b500ab739f5255a313800a5ab7b18d0660df00a975c2c0b9230cd00a37ddb1eec3063100a735efe42249d36009ff1ae15a2c8d2100a34aa1b2b4546e90099fc1afb645911b0099ce64729f7dbad008faa1bbe48ffb04⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,109161,0x9f8e5654e6511ca009f9bd980003a281009fa4b9620219c5d009ba3c7868b388c1009bea2789a4eacf6009d0920686517b6c60939c64b1e205a840095d7b57428bceb200973a7f8af1c570f00a97a4b0f22c116f00a3bd8e101d7838300a7b0236ca5df05000a1e92b3104a40dd00a5a93449949f782009faac5338f7f46b00a353b9a3ead2e1a009d15d9657c2c2b5009f4fb6778521fb300976aa0fe5e4f2a00095f84161a273ca9008d1e1f3eda7a7e0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨250,110085,0x9bcb7907fe917a4009bd9d6d068afbf800000000000000000009900d9bb8acb46400992926736644487000000000000000000091495f3ad94f6f200933b0d56782b37200a5b2e76d05ff972009ffaf7003e2ab9500a3ed811a14fd324009f14c81e3cd928600a1e5587ddd53cd8009be3da65176f5f7009f8c1336cd6d127009944033369cc270009bae7bb14f063b20093c03ea7c96e89a009340d217a304b0100895f7bb31fba618⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,110125,0x99128606d2606ea000000000000000000000000000000000000954f4d7a9bc854f0000000000000000000000000000000000008f0b6185df5d6b400a1f5993d48d9bac009d228e039ceb8d200a11d0de629b640f009b3e53e3354c85d009f1a4da3b4d0544009918ff18eee0dd2009bd33e5017c93f80095794d760641aa80099034714b88e705008fd4148eb763d83008f80f61575d868900857fb30e88c1ec7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110147,0x9f25597b82776d9009951a12a83c8be2009d4d2cd771d16080097718a0b9599a83009b48e59292f146c0095441aaacc3f22a00990c0600e29a11900919fe5d4a5260f400951a2887ae44a64008ba952035fe01eb008b8dd5e1529613d00814b7da854d3e1e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110826,0x91572c6279594d600916227337bfd1940091697affaab0b42008d6e0d05e10aaa7008da6c641c3d088e008dc6d769179fdcb0085699a85ff57a370087a9dab21043b97008912509edbc9771009b553321889bc5e009587b8aa75b035e0099800f8971dce7f0093a7d2f28b0a1930097752e528ce6f8400916e5535eaa2027009527314705f77b1008ddafe76e5cd7d6009124422306963f10089393ff5c6aa7690087927cbf41254ec007ddee85906b3c92⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111122,0x8d8f7756540cfe2008d9b64605bc8b8d000000000000000000089c6aff33cabea9008b04a0ed275c99700000000000000000008320c7a4d0870e5008522692ac629960009782deab5e36ba60091bba6d6f49dce10095b33f7de642399008fe08d11373a79b0093a9cc9b902a569008da3952b453cf8c00915acd77788b69a008b1a744c228514a008d7c448dfbc605000859050714ab9e8100850ba57304f4ae4007b31e8c8f95dde1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110518,0x89d315e33f5966d000000000000000000000000000000000000871df03cc5fa1950000000000000000000000000000000000007f86aff63e95d070093b0582ebb81e88008df023e226c57bd0091e92ee6c0c5131008d0eace255ead8f008fe35a8e3ede7850089ddcbc89e66354008d8fa3a9eae005b0087411c86545135b0089bb5ccd655a23a00818731cd6e2353b007faf0f87f01aea80071cc89e91e60586⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110264,0x8fdb542f036ef71008b10aae6f1a014c008f0cfff29f130f800892951b02e4f187008d0846c150707f3008702f6144463d970089aa30f02909ac7008344228cd16fe800085ad132ea881bb1007bde7d6dad0bec6007767270fd217458006b04c48830e6e46⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111440,0x81d91806c890a090081f10a5042e29360081fe994d4a94529007d9b4f0a849ef1b007f04df7b89ec071007f200ee1b88a0350073311c3722cac0d00776bdf5989600f20077f141a2a2734bc008d011e63163a9b2008725a764b9700cc008b1e3a842c609700085395c2073b7d4b00890f3d97e17eb4b008303eb2e76c8aea0085969c587bd0f23007f313b7ead70cf5008153506cb8973fa0079200e59a488f47006f08656f7eb002100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113346,0x7dd5647758208c5007dead457fe7f5ed0000000000000000000799908351f3de57007b02cb62c7779e100000000000000000006dcba4d6aa2f8bd00737736c2ff638a40089085902257e04e00832bbe2e1fc49aa008720e684a3b2d6d00813966bf5e150bf00850be3330344afe007df90e6e5fa94ce00818ddacc4e608b1007b2444848c56c12007d67a29d52823560075293ab345919080000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114581,0x79d634b1c980ed800000000000000000000000000000000000075bf38a896aeaaf00000000000000000000000000000000000069d9f86e20b874b0085062c964135f6c007f27e712e7fa4ce00831b85d42e219b4007d3211c93c8e2ba0081043cceb414af60079e7124dc78309d007d80ddce6ec73ae007711bb7a036d5eb0079621304be7ee1d006fc08f432ff33dd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115500,0x7ffca84d6698dbe007b1e0fd9a21a698007f10679390f60f50079248c73da8d6ae007bebc4e67b0050d0075c5850a6f8bb5300795e0ae9536e72c0071c62568693a69500751e67c183bed9a00671b4f7556d38c60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16712365970759967114199645338752928120789559133397381244313619

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,28⟩
def factors := Factors.ofNum 5280 9807 5956

private def p28 : Recipe := ⟨0,65537,0xd1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨459,65538,0xd7bd01f11c58ade00d7be5eb6283ecbc00d7bf43c6059fe6a00d7f1e4579c0314900d7fcc7c77ff6cf200d9017e02eec468b00d7296abad6cc8f400d78140703ec785700d7b0ec950b3eb3b00db250a8723fffe200d71ab52c331280e00db787de00ebd2af00d769d6d5138f73700dbd8536cb809fb500d7bfdfd4f816ad500dd1bc03b943973400d90375eec40ce6600dd318c4010d1dcc00d7ce199ea79a4f300dba4a197d50239100cfef35edc0dd6cf00d7be767d131e71100d7bfd3421f048ef00d7c0b851fc65a9d00d7f3afa2478693600d7fe93122b7a4e000d90263a8448628100d72b73fe333771700d78349b39b3267b00d7b2f5d867a995e00d97f5ff9609922d00d71b8febb6a7c3300d9ecf62b819c7d600d76af80622f062f00db3588eb10fcc3400d7c15460eedc70800db743b893def78900d9045b9419cea5d00db8ea44a3523ecc00d7d022e2040531700d9fbf8fe85a064900d106e1ed00c935d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨615,65538,0xd7b08c79734f38700d7b34058b2578490000000000000000000d74ba3f3a5519f700d7576f72cc4994d0000000000000000000d33b26b6821002d00d3e94e1412d55fa00dbfc713cb3f50a000d7cc188ad0ede2900dd04da828f03a5500d7d33f8e43ab64000dbfa95a46e5176b00d7b5192cacd743200dbbd855024e48cc00d75f050d395a51300db2c769eec5c44100d533dba8f03086300d5187490c58c37600cbefc5f30c206640000000000000000000d7b3b3427f70f1300d7b669491c876c80000000000000000000d74e5bcca5f3f4e00d75a3080629352c0000000000000000000d34083cb429d61a00d3ef4bb7a620e2e00db5122f6e609d0300d7cf1a99c03674200db5aa8ab452748800d7d66ed4b2c49bd00db515e8c42b6c5900d7b84394bb9d8b000db29a76b064946900d761cbf2371580700d99143ab17d257a00d5370b9c5c6202900d3649724a7c9bf100cb9d256c0b411a3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨356,71997,0xd5e8b5af4d19612000000000000000000000000000000000000d5202df9fc4d7c2000000000000000000000000000000000000cfca11d0258c0b400dbb19586b7aadbe00d7765488f49d5cf00db7e727afc79d9800d74402e70824eab00db35aa7e10e819300d5eca764904f9bf00d9b3b9aece937d400d52cd97806d4d8b00d7b3d060bb8513000d164fc6c1c797e900d12317f6ef633c400c767b62947a8ec2000000000000000000000000000000000000d5edbac71991ad2000000000000000000000000000000000000d522b44670cb131000000000000000000000000000000000000cfc30bd16bcfcf600db22320f585b66e00d77a287dcbb97f900db00e4fda60eb7900d7475d7b9d6615800d9a16747dbfa95300d5f1b344db5c4b300d9271d7adc16a2d00d52f74c5a4fc2da00d727f6dc60c0aa500d162556bb3bf4fa00cf79f63b04859c200c74b274f1216b0a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,79329,0xd9441842c814d4b00d59513b923cdaa100d902e9baad280fe00d539b65d16326b800d7737ad98a67ebd00d39b73baa4b94c900d5c441ef5b9a6dd00d19da5eefba4e1c00d37040505612f5c00cd474fcde27a55800cb433ab7ddf13df00c3149f861af8c46⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨506,85066,0xd10a4e9981560cd00d111963ca982c4300d1165e387cf2d7d00cd7d19cfdce4a2100cdb797df4b0e33000cdd8ebe332ed5bb42c572873a45cb25600c910ff667289ee300c97651bf1c7429200d79f1e4c44bfc1400d350909d377a3af00d731bdc24a0dd4c00d1e05b3dd3a695600d58c69c9dfd4a3600d119a01cd01a8b300d3a699a6d9b39a600cdee11ff9955d6a00d11a9f6d1590a1500c9b4543af924b6800c791d74e6ed31f600bf2f29a4179d4e600d10aefd6e4068ca00d112377a0c3344100d116ff75dfa357b00cd7e679c6cfa9c100cdb8e5abdb242d000cdda39afc30355d42c57c3af4321300400c9128e8c71eafae00c977e0e51bd535d00d7191031ff9918200d351393a90e9d2200d5a05268efdb59100d1e15396a0f5c9e00d50f2cc6f6879b900d11a415a32cb0b100d323ac7173853f300cdef5fcc296bd0b00cf8d3ec6518dacb00c9b5e360f885c3300c7156877345844c00bf333f4a17a4a21⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨598,89181,0xcd522662ff6e51700cd5b15e045372240000000000000000000c9e09e0234341fc00cb13183466b341c0000000000000000000c313b354cf93ff700c54fe25f6919a6f00d527f8f9ff073b700cfd7016662e649e00d39f7c392aab2d000cf3f94c880c048900d1ff58cb6c0d20000cd614b89ca3184400d105eaa894eba1e00cb2a3d83b9d1c9100cd654211ce1d03100c5f5aa67b17b49900c3d0dca7b2ae89b00bb556bf629d6b220000000000000000000cd53bee0ab3feb300cd5cb2187a6006e0000000000000000000c9e3718228e8aca00cb148f55c3fcf070000000000000000000c3195fec4c9288b00c552a7805d0fb0100d3921f6f8c918c600cfd8f1ea1b92b7500d31be5fbdc82e1300cf40f13dfedf73c00d15edee8b3a142000cd62ea4c511922300cf6a0d80d88af7c00cb2bbd22b7ba35800cbf3501ab6020b900c5f8bac6de6eec800c3453274784e68600bb5637685c8381e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨638,91465,0xc9a40e47c14ffaa000000000000000000000000000000000000c734ecedf7424c6000000000000000000000000000000000000bfb9ef54fb32f8f00d17fd212de66c8300cd2e4790533af3e00d106bf8021dc21300cb8fc91abcecf9000cf3adbafb6cb96400c9aceecfdecb09800cd3a207873447cf00c75a2014781305300c99c79e6c75d16700c1d663feed9eff400c1036d19bd15af300b741be367878944000000000000000000000000000000000000c9a6ff0c71908b4000000000000000000000000000000000000c73768d97b5547f000000000000000000000000000000000000bfc1bb877275b7a00d10534be6c73ada00cd303512c40e87400cf67ba7d8dd1d5800cb9267e60abf21000cdb0c82717efbba00c9afe77f491cf8700cbb2bf95811439700c75cb80282aa46600c92068b59be6aca00c1dabfa36be80fe00bf6d1c081a4b5f600b740135e14780a5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨691,93016,0xcd417a83b97944c00c9743bc0e1c6e8d00cbb294edb8431f400c7e2187485b95cd00c9fce7e8227e20f00c5f2fefc77e0b4b00c7e859a777b641c00c37100c10d395cf00c523fd42997c93900bd5a9b1a0a803e400bb6146807b3d1df00b1db49ee7fd31c1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨507,94910,0xc1f3029a043bb0100c30255760f0154f00c30821deadda4dc00bf16e4dc96472ce00bf4b12c3d38b57a00bf68cdea7eb660042b5ca2fbafae64a900b92cfaf968ebb6400b9984650ab358d000cb16a61affe530100c5b03f661bf825a00c96d2e2d92bbcb400c50fc5055ad37a500c7992bdab422a5300c30c153001d596d00c56ccba755c306a00bf7babadf58fce700c1744cc7a3d1a0100b9d9f08e6ab1da000b7beedf19a4426400af393a9f0c27e1000c1fbffa4335211400c306d3fb268c85800c30ca063c5657e500bf1e790657e77c600bf52a6ed952ba7300bf7062144056af942b70ac7cafa503e700b93919c9795c15200b9a46520bba5ebf00cd55ea91e13f19a00c5b67a5e031a96a00cbc01849abacaea00c513cf5f2f3727500c9f612efbc4902f00c31093b51960c7700c7bf9f64b41bee800bf833fd7b7301e000c3c8d4b677e398800b9e60f5e7b2238f00bb1233dc0ab56fc00af5319129c59ace⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨835,96538,0xbf0c1d7d4012eec00bf1540c7cd80af10000000000000000000bb36ffd1d49dc9b00bb702a7734510a00000000000000000000b351bbe8f9236f200b57b5a8e872bb1500c733254a041df1400c1d9116bc31420e00c58be3a2eccc0da00c124639266c17e800c3b4fb5fff7df8100bf1ba0602aa373d00c18797e73b6c80d00bb965aa2a98447f00bdbab847ab522da00b716930ed4b85cd00b5060344d820a8800ab7266097fd47570000000000000000000bf1691b43352d6400bf1fcf99cf151d50000000000000000000bb48f5cd3a3087500bb82bbfdd0cf50b0000000000000000000b3bbc416376fe1a00b5a1b2e50640f8d00c978e221724d3da00c1e7a46dbaee31200c7e5c6b24acfe2400c12df08820d13b400c70c197995b039000bf2641527fe264b00c3e081449bca83a00bba94edd1e819b100c10f9eaf788c1b200b72ae3ae4e48ce700b74180c2d9b312d00abcb1a4bbdea158⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨946,97108,0xbb27e69ac491ae9000000000000000000000000000000000000b77a08977072485000000000000000000000000000000000000b10b727839a88a200c34a0cb7df6711200bdfb139f1a0115200c1a7a1bee65f79600bd387399d154fe900bfd3b462fdfe7cf00bb2fc13f3be66b500bda79dc8cc24a4e00b7b2e5d563d8d0100b9ef80252d03f5f00b30c62389f5c94700b126f98feb2c2b300a7660ec6be7c8ae000000000000000000000000000000000000bb3b0568ba67659000000000000000000000000000000000000b79c7b9389cea8c000000000000000000000000000000000000b1631b6cca4661b00c594fcdb1f0058000bf0a691686410a000c503e8ac2f36f3700bd498dcec2b4d5800c31ef2dbfbf4f2900bb4314c8ab14eb900c103e63e01bf3b600b7d6b267c3643de00bd30008eceee3e200b334ef2a8bf9de500b369f2f9b87192800a7df98e97b7153d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1138,97226,0xc1b121c6ee711a900bb23a36bf0132e300c11590c2354500000b9692d80780c89100bf3155cc881ec3c00b76193ac35eecab00bd109fe9bd787b800b3f15bc62b29c4300b92e99aa180084c00af14c859a59795200af5c5abc158ea3a00a3b031523f0e65f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨658,117403,0xb550a6e40cb151c00b55e0d50c8201c200b566da5205d1b7000b13b7cee3ec2b7c00b175ebb3f77f24900b1973701e50bcaf42a7e51885aa9f0a700ab335117f90c56a00aba1c38000fef9d00bf83e288d884bf700b9c8651b99b6c1900bd9b80b827f2fb600b7cf20da9b7948f00bb72cee1128917400b56cd9470b31e2700b90da72d288cd8600b1ac57973b1474000b3dce04f23cf08000abe55bac0a3906000ab02633ad880fd300a105156c16ef75b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,114616,0xb15d3ad0337e56100b16a207473123160000000000000000000ad6037cd627eccd00ada07d640dd9a300000000000000000000a54cf7ded7a082200a7773b4ddc55f6700bb74c65ba8a299b00b5b45f0f6eadd9700b9951c9012ac1a200b3c6655293ba23100b778d6a8ce8146e00b173234ab0dfd2700b520706a207944b00adcb6a7744f83a900b11e21e94accf0f00a916e39ec886cc200a71961194de46d3009d22e84814e3bed⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,112873,0xad7d694a0a35e2d000000000000000000000000000000000000a9a98b0273f7d27000000000000000000000000000000000000a1f87b7c5e8da4800b77866255399d7700b1b86e62f9ef4e700b5a009d2a96a2ae00afd37f70b76ce1a00b38c0d84556f45d00ad88095fbc02ea600b137801f0cc1bbc00a9e99af90f8623100ad3e5eaaedbc02e00a50393301513e8900a3349eceaa71b8000990e64180f52147⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,112082,0xb38c194d05df0fe00adcd599fcc3693e00b1b87f8ca0296c400abec940007671eb00afa49e64e7418fb00a99c9d45c3b602200ad464627f485bf800a5e72ea49a8d4f800a938624fcd7f7de009f7aa8c5c113db3009f244d8523c338e00939bb03a861e45c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,112832,0xa5849299aa7831a00a5932c67601e2e600a59cc349493f17100a16879766eb87c900a1ad5d742c8304600a1d49e3372fa6a04297da026933e8606009b43bf90cad8008009bb8f707aa0372800afa6e5bd23a36a400a9e71a80cc464fa00add15dc8cda4db300a90076482fbb69600abb2cdf3ba3e89a00a5a34bc80050c7e00a9428162158c36600a1ed86c68d5f84100a512d7c1d6dfcf5009d0059ec868a73d009b05751e250df6c00910b6ac74e693d1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,113819,0xa195b8f5cac8c3f00a1a4473bac20dad00000000000000000009d8a348b15bbbae009dd50f52eb1095c00000000000000000009560a891ddebc770097907bfebac1ca400abbaa85e307fc2600a5f82f92cc9022200a9e37752affe81800a507ae2e7e94c7900a7c2914780047f500a1ae70842a6fad300a554a0f860b710e009f038ad5eee3cc900a143d2d29fe33ab009928e22103cecb200973786d31c8f0df008d36b6a6f4e8690⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,114028,0x9db7a2161376fb700000000000000000000000000000000000099d810e7ca6a4e200000000000000000000000000000000000093108828379c54700a7cf3889953b98000a305edeefc7935600a5f9f6f688f223500a112739bf33914c00a3da309ccd147d6009dc3ceb3c0a301c00a16bf79223c8ae4009b10ee606449c79009d66b6551b75f70009517571a6ee07eb00935b2021203cc8f0089255538cc704b0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114129,0xa3ea81c8a9d987f009f1357ce194ba6f00a30b91d961f5375009d20247fa05f409009ff3f83dd4dc2150099d75093c20ec64009d79ffb054ae2b300970ddd77496b38d0099604dbd20f32e9008f9c62b63c607fc008f3dc3524f7597e0083ad7c6bff41426⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114875,0x95be346a0e7ac2d0095ce2beccd0250f0095d8d3b962e41f800919faa8b32cf5bd0091e9476f775a065009309726bca2f6b500892466472e36d59008b7fccbbfc48a7c008bf6d76b5f09dbc00a101f15bce49fc1009b20cde6a8bcd8a009f16aedc754d77e00992a64ffffba126009bff62adddd97b90095dfe228802fc4a009974742d22466c200931685fec08e96a00953b18d42a810b3008d212bec97cfb72008b17a4da54855b000812c3ea7b9925db⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115290,0x91d31bdcc5424260091e3451ed48f06700000000000000000008dcc226d62c2187008f0effa4d363b75000000000000000000085a94076f7167960087e779f1f7c5e1d009d07f8f0f97d0c70097271917d3f9570009b1cbec494fc84a009530e05275fe836009906b0486a73a230091ee65f880e5eea00958a20265e329f4008f29e661c735e72009177ed3598b290a00895ba9fc430529e00875c8aa3c9f4580007d6afa7b5bd8900⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114763,0x8df1e310ce6a2100000000000000000000000000000000000008b0c19322db8835000000000000000000000000000000000000830ed98a03a7ebe00990b995616a6abd00932b45f0766c1b10097222f9559a1cf600913766baee744ba00950e99797cff270008dff4d513dc2c1400919e0f3d1f84b44008b34fa9ca1c2fbe008d98505062ac02700853a63fae9e1b0b0081f759cadf1bf0b00735ce98a4f7830f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114383,0x950d8c1f4f3fe53008f2d8291ebd7b85009324dfd2d75dbef008d3a330e8f2d0410091108819c87a3260089ffa82453b6b4d008d993cbe143720c0087204f04ef9d3ac008972aaa8f26aace007f44f68eec019f80079193c39e863425006b2536481223427⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115319,0x85aff2fe3d763f30085c79b1e18543c00085d5001d6761e5f008151089bd6126dd0081b343aac91c95c0081e3a00914beb0a007596e7f2740c7ef0079ec5cd77e157c6007b50c4a1fbfbac600910cf0e6cb0fb0d008b2bc56e8dc2725008f20473582b4b93008932b6f888de0b6008d03b95f24614650085de2090660596200896bb3e2f6278ec00830116ad89b0de500850c420f84e80f3007b8652898c437f2006f2d000ab231e6400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116944,0x8192e3f360f7c4d0081a724c339cfc6d00000000000000000007d3824d515b9af0007d964af008ffed0000000000000000000071327fb6c9489df0075fbb580c78e7e6008d0166f790d979100871d2f1d1925a7f008b0fc7271f65c1d00851ef5607bb1d450087e142d476e91900081b491860d4fced00854fb88d0aca795007dd05143b55a7640081105acf070fe9f007792993925ace180000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117974,0x7d7e1401a839d0400000000000000000000000000000000000079473267396de600000000000000000000000000000000000006d3c0d54a17f9580087ded00154695cb0083083ce85c2c0530085f55adb3db3b35008107a80248104090083b8a6d274d090c007d8d4a6d02ed794008133ab261ac76c700799be29af8dbdcc007d040e1b923143200732f7a2b654d44e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118700,0x83b5ea43ab0974f007de20b55aa158730081c72ede5ea9c0e007bdcd59e126a7d7007f8af67860fdee200795fa9fac1650d5007d0b768e58ddd13007545a466ff9209b00779cda9503ac6a1006979d53f4b923130000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22720394237539688080607317247090007748695691441199168861211210

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

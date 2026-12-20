import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,29⟩
def factors := Factors.ofNum 5351 10066 6042

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53c237305be85d000000000000000000000000000000000000d73c237305be85d000000000000000000000000000000000000d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨571,65538,0xd75dfe7188a8f8800d735990e03dd54300d7d31c446f278de00d79d4903d2ea5c300d937208ad48307c00d911daddd00ff5500d99c750f845639e00d96553f9491518300db09ab17db6b1bb00d9a7da9fc4ad2c700d9fe9ad2d947d3900d1d47826a87ed35⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨404,65538,0xd94f22729157a1000d9518ea620df89300d95325fabf8ad6700d91321a5060355900d91fc37660c92e200d926f60c345641700d30e8a9805efd8600d57903d84fae67800d5fc38d6bbe43cf00dd5752c2a1d289300d93b5a38abac7a300dd7348589d39ce300d95293c937b8bc200dd802c7e00e23cc00d9543b7db5fd2df00dd6c95199edc4d300d92b874944dc4fc00dd0cfda56c92a2c00d72642ca9207eb300d5df67ebfd006eb00cd2ee01e45e21b600d9505988a65b72f00d952c5bc35e35b200d9545d10d48ea8600d9144dcf071f24900d920efa061e4fd000d9282236357210600d315a8787fe5a4900d57c92c88ca94db00d5ffc7c6f8df23100dbd1e3dbd9d8ec800d93c622eb94be7c00dbf895beb6454ca00d953b92fc07b41a00dd0584b4874fce500d9557293cb00ffe00dbf1d37dffb560300d92cb37345f81ec00db6f3cbfd21fb6e00d7280a42b0855e400d535a482f3bdd7d00cd36786a24dd916⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨338,69761,0xd7a08ba99abd17000d7a4e1f524b3a970000000000000000000d5ed1ccd84b528c00d705cc59c6205010000000000000000000cfa287fbdf1445900d1de1d61fd28a4a00dd554cf83d9b0fc00d929edc7d7b302500dd37417fd0072ee00d90b1119472695b00dd05cc3c784848a00d7a7db966a3d47c00db801b150afd8a800d70fb3a52b0070000d9925628383d0dc00d35c9c94d41cf1000d195afb615f924c00c92cea5bc2ac14b0000000000000000000d7a3bd03571950600d7a816e7b1080c00000000000000000000d5f143fa708156000d707ebf876f26ab0000000000000000000cfa8fdc5c08dcbd00d1e270dc90ef94700dbd3ecb8656b8cd00d92c030c78c858e00dbac28993fb6f3000d90cffab802bbc400db6950f20a75afb00d7ab12fc4e74ad000db0a5b2a72db02500d711dae67658b7900d917e19b073ede300d35f1c2e48f492300d11326913426f0200c91d84e12036342⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨320,77768,0xd57050cad6310eb000000000000000000000000000000000000d36f9319a109bec000000000000000000000000000000000000cd5bba98b4ede5800db9e1cdb2adf67900d75bb0b6e44c93c00db501fa82c2ca8300d7136f35b26ea2000d9ec20e539f775300d574755603667e600d93249db8f81f4500d3870f8a6afd4bc00d701cc64c245c0200cf5941bd63b663a00cdb7de6aebe096800c51835bc8589065000000000000000000000000000000000000d5742f355c54443000000000000000000000000000000000000d373192df2d9a3d000000000000000000000000000000000000cd5bb1b8620257000db1dfe4f242794c00d75f5cff7a540f800d9d2599d72186d100d7165a3fe34eb4600d956b4b58bfbb4c00d5785ae7b7b06c500d7ad2cb2afc5a4200d38ab94d5a587a200d56b5a3d286d01d00cf5a298755661f400cd302ced1b5251400c50ba76c31c577b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨506,83820,0xd9014f8804c6e0400d531ec89867849100d78388dd379884b00d3bc8e0d66af2c000d7020402fc42d5200d30ac83eb46133600d51d4f07de7d7f100cfd7823f55d59ce00d18e913bc94835c00cb0aca7a763e27200c91f2f46ca7131300bf978ea78a26d31⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨562,88769,0xcf2fd73c360a8fa00cf3947f856fb46500cf3f7b3661304e600cb7970ae1e8346b00cbbc1d4b2d54dda00cbe21ac1bbeca8a3ec33c21bf5cdbc6100c5c3949b834ea2900c7346094d30cf9a00d713ed9ef645ef400d1b7efa6233f3fb00d583c3fa99f67ea00d12a1a019fbce7a00d3d83d20e3a300100cf43b4970a235d400d1cd6cb3829935c00cbfa362fda613ff00cf05d260572c46600c766ebd4c99588600c5443689ae1f18300bbceae857b7069a00cf326738924a49f00cf3bd7f4b33b00b00cf420b32bd7008b00cb7e3bb94f517b500cbc0e8565e2312400cbe6e5ccecbadd33ec35799802f136bd00c5cc80e137690e300c738d6b7ad1a2f700d70e986f4d7b6a000d1baf186a95172c00d57ea7467892c5100d12c359862bfbe300d3d4911958f813d00cf464493666317900d1cee1efc24723100cbff013b0b2f74a00cf0de4d533953d900c76b61f7a3a2be300c54792ddb60011600bbe3740c09866f3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,92481,0xcb5d3163b8804eb00cb67d21411227640000000000000000000c7b592f253315e400c90027b881fb8980000000000000000000bfd144224c4aa2000c31693ea4c9dc6c00d35dfc23b0dddfa00cf1265abaaedd7500d1d7bbc10dd61cc00cd63ddd38a266b100d112a6823b1017c00cb6f3823b10fcf200cf04ff86815e5db00c91916e37837a8200cb3cd5185feccb300c39e528191df60b00c1756dcfaf4e92700b909545d7e483e10000000000000000000cb635f136d0b54200cb6e0eef32129ae0000000000000000000c7c05bbe4902bc900c905bd4e30f610d0000000000000000000c101ed173cac36a00c321ec811469a0300d358378d0bd430200cf1663c2220300900d1d2fb5d41d8eb700cd694e5dd5264ed00d11135b46ded08f00cb757f549217e9900cf05e984c80a36200c91ecbaf65856d400cb42f9c4522b26900c3aa8265e4a364700c17bb91e0edaa9a00b91550a7fda8a42⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨667,94409,0xc791ec1589bca72000000000000000000000000000000000000c50e0d81fa7ed6b000000000000000000000000000000000000bd7054f14199afa00cf9ae8adb879b9200cb3f6ac8ef85a1800cf0f96781cdf5b200c9964de52d957d600cd36a498b8abf5700c79ba53d98f2b2800cb2458cdb95309300c53402f7bf3b46800c76436d852c914000bf852b0f53598a400bd9eb3712e58ceb00b3f210530025b10000000000000000000000000000000000000c79d4456ef4677f000000000000000000000000000000000000c51815a0116b789000000000000000000000000000000000000bd99c1054ff117500cf94baf364d9e4c00cb46e72ba83a07100cf0d39c7832731c00c9a063a96c2e6d900cd3549ddb0da67100c7a71c70fc4b6fb00cb254bef0ec00aa00c53e749fbe006d800c769f1c0c91ac1100bf9acbc518ceb1000bda6d9526c6b6a400b50d5770525d0e7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨887,95439,0xcf9244f14bb812900c77a2df7bd30c1700cf06c934b6e967700c5dc3ae9553d6ca00cd27a7d7c1de29200c3db18a227c897200cb0df79dc29fd0800c151125f969bbdc00c72ff8c5c6e34e400bb4a63d228a2dbc00bd4f5f48a36028200afcfef4de2f71f5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1270,96453,0xbfd01f394dd8ae200bfe0ef0a4830e2300bfebf9a9e33c45d00bd03eeb4ebac6bc00bd3398b3a70128200bd4ec13b69476d100b50036649c1e54b00b72685cdad32a8000b78ccc15fe84aef00c90ed86eb8146ba00c3a15a5395dd20e00c75d4b042b7f08b00c301ff01a14731b00c5809202a52e67500bff37f6c5a76e0a00c3528e89c3197fa00bd5ffd0ef9ff5e800bf5ea8fc3f8795f00b7cb63dc57181af00b5dc044fd2048b800ad4263c945d55b800bfd01f394dd8ae200bfe0ef0a4830e2300bfebf9a9e33c45d00bd03eeb4ebac6bc00bd3398b3a70128200bd4ec13b69476d100b50036649c1e54b00b72685cdad32a8000b78ccc15fe84aef00c90ed86eb8146ba00c3a15a5395dd20e00c75d4b042b7f08b00c301ff01a14731b00c5809202a52e67500bff37f6c5a76e0a00c3528e89c3197fa00bd5ffd0ef9ff5e800bf5ea8fc3f8795f00b7cb63dc57181af00b5dc044fd2048b800ad4263c945d55b8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨537,97281,0xbbf262d566164bb00bd01c4246d23d1a0000000000000000000b9251ecf91c4c1e00b959c1381ece02d0000000000000000000b157a15cf5c18d900b36e2e96d41e5ee00c521b29aff6922300bfbcc14b212e46c00c372cacff63690100bf1108db7f6ed7d00c19707d5ece0b8e00bd07bf6ed01401200bf6d1ff84a5333a00b97ce6c80a9b9e200bba3f618488123c00b50c8c4e00f3eda00b306fca267aa08400a9658545b5a721c0000000000000000000bbf262d566164bb00bd01c4246d23d1a0000000000000000000b9251ecf91c4c1e00b959c1381ece02d0000000000000000000b157a15cf5c18d900b36e2e96d41e5ee00c521b29aff6922300bfbcc14b212e46c00c372cacff63690100bf1108db7f6ed7d00c19707d5ece0b8e00bd07bf6ed01401200bf6d1ff84a5333a00b97ce6c80a9b9e200bba3f618488123c00b50c8c4e00f3eda00b306fca267aa08400a9658545b5a721c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨575,97278,0xb9147adcf335fb1000000000000000000000000000000000000b565ca6909fb838000000000000000000000000000000000000af050f08812235d00c133d50d4e0ff3b00bbd898dda14766800bf8abd5feabe30000bb231c19ed9b3ff00bdb44c66979256400b91bcfc2924745e00bb8d5e1532a539900b59a7dd05c9ca9e00b7d67c2702d3eb900b1005f9cedd1fe600af1fc55839c0add00a55bdb95454a553000000000000000000000000000000000000b9147adcf335fb1000000000000000000000000000000000000b565ca6909fb838000000000000000000000000000000000000af050f08812235d00c133d50d4e0ff3b00bbd898dda14766800bf8abd5feabe30000bb231c19ed9b3ff00bdb44c66979256400b91bcfc2924745e00bb8d5e1532a539900b59a7dd05c9ca9e00b7d67c2702d3eb900b1005f9cedd1fe600af1fc55839c0add00a55bdb95454a553⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨756,97114,0xbd49003c530517e00b7f9758dab83a4800bba661738db517d00b7379c2a1df919500b9d2171fddedb6900b52e1a03dfb720700b7a240359a8ee8600b19e7ffc82b58ce00b3d318808dfb7b600ab8a26054750ff100ab0999ff51b5fcd00a10fb418f678106⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨401,119030,0xb321162bdbc48a500b32d0104505840200b334d4b99532daf00adfb3d2ae11bd2c00af2fa2cc6d1b80c00af4c227727437ac3ea53ae6f8576194900a7b3b6e40f17b0400a9298e0cd05368f00bd622c29fb3992800b79b8069cb0840e00bb71e1b920de12d00b59a409026b9c8b00b945f9d0875573800b33a29d67bfaa2800b5c9ac8ccf95e7000af5e3808b76920400b1747e0458e03bb00a95a549d27bedc300a74cd83f9d09e9f009d50a7fe9e4a408⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,116222,0xaf1ef0e1322958d00af2a2c215c2bf810000000000000000000ab0d4d8b2f51f2300ab43001cd138cfc0000000000000000000a1c454dfbb9cd4100a50949c9cef96ed00b945c128cb029d800b37adee1ea1573c00b75c49d130a765b00b1831ec546c8d1300b53c102bc481eed00af32061ce9ab41e00b1d1c53df2932fb00ab66e872d33c98f00adae8c55f86261200a58c46fd0b271c100a37c2619339fb210099804975b48e370⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,114596,0xab2c8156ec49402000000000000000000000000000000000000a73b9a9f490b8c50000000000000000000000000000000000009f587bbed4e660000b53b9de11540f5900af6eb222572c8ac00b356c8290a22d6c00ad7d73577c7b57d00b13e175b3ae45ef00ab357cd13914b6a00ade2ed14caf1a6400a76fdb3c1e55fc900a9d415da9ea99a100a16d49dff141865009fa02be8004a5b20095637dc0c436123⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,113774,0xb13e437a500267400ab700f14a4a234d00af5c034a334952d00a9818e146b8c4b300ad44afaebf4151100a73996b9de579b400a9e8e449c9ad01700a3627204491344500a5c228ab9ece119009d01ebff5b63e7a009b84b91f726e823009103613b477de84⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨319,114350,0xa31d81b7ecc5f7f00a3289a7752a073100a32fe4301ab52ef009dff7be22950ccf009f31dcdc76111a6009f4e6bbe78ee5703e95385bef8e60cad0097b4f6d4a6b1b1200992a52d9797c2e600ad46c98e2f1bdd600a775ebc22aaa72f00ab624d5661503a600a5833d370ce361a00a94479db269278e00a334db4aab4c79200a5d53a1a35cb4a1009f608af7d7d018500a1814218588bdb400995b2ff40dbe7f80097510d025f57d90008d535ea18e8547f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,115103,0x9f22eb3b6388403009f2dc123c5b04b500000000000000000009b1180f1ece0804009b4770e3a195692000000000000000000091cbbe4bfd2b4d100950bb27933b5bd300a94af0de38631bf00a376be4d2d290fe00a76504bdb9b6a5e00a182a1e6708aeda00a547574cbc0bcc3009f35528f3e31cef00a1e4e83ae3b30da009b6b81268068623009dbeeeddf47ee4200958ef7621da972700938ee13d91ac6a5008987ded36443d66⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨292,115106,0x9b34cb5a50991d800000000000000000000000000000000000097426236b0395800000000000000000000000000000000000008f609f9508f8a9c00a550dbcc37cb806009f7b031b596b5a100a36c256e8521b04009d8896de36f363100a1509ec7663c259009b3dae9de014073009dfbe26411919cb00977705998ae7f240099e83a37fa15c3e00917255cce711b18008fb7b3fbf79795600856cfcf646b7e03⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115056,0xa15c5a8803fcb65009b854a97ddf1b29009f78aab1d7c1a8f0099935d6533d167e009d5bc06be87d322009744ffdca0ef891009b02f34947d263400936be14e77fde8d0095d83025e3abd0c008d08f88dcba24a1008b8ce6615e5d96e008102a40ac5e297a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115700,0x932dc1c85ffc0f1009338c45d17980960093401d57c52f842008f12cfa79ea1b0f008f4470abd80cb41008f607f146387d4d00856db4155fdfae10087e82ed117a43d8008940945de6dcb5e009d66d52727fb6a500979011f1772ab4b009b8097ce74bf954009599aa272d9376200995d0a158803414009344fafc778dcdd0095f4f9cbfd51ee9008f7220dfc5544a100919d1017859dee6008971177feb93b1c008754b9742259f8a007d67e6c6bba43fe⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116045,0x8f36a122a1f5a21008f41a41609fbe8500000000000000000008b2acc9bc259858008b61938c5dc03eb000000000000000000083060dfd5b7bb0d008532e90493a06e000996863cfbe9d71a0093914a7a9d29383009781e88a7f3009900919b3145f75aef900956074c19442bdb008f493a10aed1ae9009304d2ad7586f3c008b8596e4a6332c4008de644b52aced2b0085b801b2151a3e60083a46f012c6600b0079afb5f0c8802fb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115473,0x8b465832c06cba900000000000000000000000000000000000087580d66616857b0000000000000000000000000000000000007f4ad168ed59ee60095675b0bb05d099008f905e65b4d92d200938301137f5147d008d9d6189369e3030091657f1946f72de008b4f5f313f861f7008f0e176a6e9d0b100878e535d6cdcdb7008b0540e53e32fca0081898b8ba2aaa53007f2a7cdb68548bd006f819bd60e07feb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115047,0x9164ce3cbc103db008b8dab15619c955008f81302d2e86b8b00899b6d5a0cdcffe008d6355dd888b84d00874b5b980b509c8008b07c017514d0de00836f0ad0611840a0085d5d2ebe6a4ec6007b8be65275dee91007538585e228e8fd0067340ab3faec1a9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115935,0x83144401ea68783008323960eee7630200832c42bc79fe564007da7ee66253ade2007f127e67e3ab2ff007f31470db98f2350071eed577dd0ba7600772bcefb18d4e7a00779a2b693b64120008d5f60efccc3dfd00878650dc8d41e3d008b766d541ab3f9e00858cb9ef2c792ae00894ea84d86fefcc0083322bdc72062c00085cf9ea605b4c35007f44b9aad019d2300814f721f923dd530077db6a110ed4ca8006b3cafa5d2a773000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117503,0x7dfe774f55958bb007f0c423aa89cfe7000000000000000000079842f87fb19af60079fb9d8d364757c00000000000000000006d74bad6f21c89f0073352736b2801a400894c7ac47e9cf5600836f2ebb70e542500875d333679709d500816f4a4a12717db008532f9b7f465df5007f14e42092a45210081a824b39f4d2d7007b229b6fca10a90007d522afba4d435d0073ea592ad512e0b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118493,0x79dff6b31b7d62b0000000000000000000000000000000000007593fe83a57a517000000000000000000000000000000000000698058ed2ac87a80085321f111aa16af007f50d77addb6dd500833ef8acfe48866007d4e428a01fc21b0081167b32edd82db0079f364ad7678f3e007d8160d93c387100075ff03267af0ca300794133df57c691a006f7195e51f0ae460000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119191,0x811561ccf81ba91007b306fac6591520007f1f013b87cc08700792b9aca1f06b94007beefeccbd6e16a0075b668e8ff88c7d00794c83de403c25f007190a85e414c5910073fc4117012cb910065cb7a7c15535ff0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6171268603539202426267686172805499767050494689783930043247756

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

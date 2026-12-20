import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,28⟩
def factors := Factors.ofNum 4263 5128 4421

private def p28 : Recipe := ⟨0,65537,0xcf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨37,65538,0xd713e1c68bb296700d7149824f72665d00d7150feb454407700d7532d9048506ed00d758df1774b897900d75c1d923a98b6500d72fa16d1be1f5700d75d8f04e5a94a100d7767c774986d0a00d94ec1c01fb429d00d54480b3d60ae4500d9b942c807e65ec00d5ab5e7c7c61bff00db2086aba02584a00d71561854b3003800db740418a050aa300d75e2c90533416400dbcc266977d024b00d785bdf6ec137d300dbbb8bb8c8ea25200d1b6be8885aef7a00d7107ea6728fc1000d7113504de0390600d711accb2c2132000d74ebc8f7848b3500d7546e16a4b0dc200d757ac916a90faf00d729e9b3dbfb46000d757d74ba5c29a900d770c4be09a021300d5c97d905ecac0900d540ae61401546e00d72d947fea6a9e600d5a6430f09ee1bd00d78a61ea70d8e0500d711fe65320d2e000d7fc1d8359c098500d759bb8f832c5ac00d93838abdd606de00d780063dac2ccdb00d918f96139d9c8a00d17da0e86bfbbb4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,65538,0xd7536753c3c60c600d75511062a3c5f50000000000000000000d7216338022ae7100d7292294b5e42410000000000000000000d3a5afbe80c55b400d5172f913969f5900db616783600276600d743643e08b890000db7a18233a526ef00d757778df6bfaa700db83bcc4767dc2700d75633cfe347ed300db6f93fbb47e7ba00d72e1a81660598700db1933605afb77f00d54632238475a4300d71ea6ffd370dcb00cf78997024a0be60000000000000000000d7492b5f867896600d74ad00e9584ab10000000000000000000d715d50badfe52700d71d7d9e851cf200000000000000000000d3720ac99a7c9c200d3f8f7537fdada400d7e8f9d4e355ac300d73b4280bb0a8d700d905f6de40cec1900d74e500e2a5201800d90d19b0fd88f2700d74bef6df995e1b00d7ff83e3d32f51700d72267153f9efdb00d786c6a5b5cc8b700d52af445a3b034f00d37dcd287d3cdef00cd7fb650d383882⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69870,0xd5d08a23e2dc6ef000000000000000000000000000000000000d535c44e9ab7145000000000000000000000000000000000000d19a19a21ecdae800db6bf33953a624200d73dee0d4571f9400db4e39a9715a6a400d71f8949669d5b600db1e0f8f524976b00d5d38b243f4f14c00d9b59a5b27f611900d53fe8b6577b51000d902b0c14099fb500d3077a46df1ae2900d3bb0aaf065553300cb755bcd65e1054000000000000000000000000000000000000d5af8f7b75219f2000000000000000000000000000000000000d514da5d4c0151c000000000000000000000000000000000000d12b3869be3fc8700d7fc4b68937f22900d72e5ca6e7610ef00d7d42c0cdfd43b300d70f5e1f801960000d791caedf0c7ecd00d5b27ad976770d800d73470d77d0040d00d51eab57d80eb3800d56c8e75917677d00d19a36db34e11a300d128d95a50e00ea00c995ab21eecea21⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,77185,0xd74d1e5f67bd2c900d56cbd203007d4000d7169fcaac03fda00d5248bb1d22d06b00d5abbaf3299c25900d39580cf20d03b000d521a4b87c8c6d900d1c0a6cc1b00d1500d323f4bdd8f378d00cde2ace84bc996d00cd4cfd5a02c2e1d00c5b59dfcd6fc308⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨386,82583,0xd12f7910a13f6c300d136a5c1d97d93200d13b5c0b4ec069300cdf92995591b85700cf1c4d61fb8475e00cf2e60627e1314c00c778e8e34fbd0f500c9cfbf74985a1ad00cb3294ec7b71c6500d7a1b0972b8be2e00d35670ca54b62ab00d73e99cedc7c7ae00d1fc74803b2e0c200d5b309d95056f0f00d13e91e11f8712a00d3f7701cffd758900cf39d883a8170c100d19041fe0b7a13300cb604db3f16d30400cb16cd953afab3600c1bca91d5d9cfa000d12d4be20b6310800d134789343a137800d1392edcb8e40d800cdf448a1c93f3ac00cf19dce8339650900cf2befe8b624ef500c76a681177da8af00c9c87f0bac68d8a00cb2ef4b8057925300d5272199a3b0e0800d3544cbbff3716300d3c46ad0468fe9200d1f93bcf2b5a51f00d33613b5c84156600d13c64b289aab6f00d16941446fa2a6900cf376809e028e6d00cf2215ef92ae9fd00cb5cad7f7b748f300c77cca6cff85d8400c1ab7affd9d1859⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨443,86257,0xcdbc8123d9ebd2200cdc6425f17bdcab0000000000000000000cb700a8f8ab263a00cb99737dec7eb620000000000000000000c544ed2c35ef28c00c740d7b5dae568900d5526f19855dd7900d110d38efe7721c00d3ee4fa693a992300cf833bd2b9cd10700d3424bb2345c59a00cdcd067a6e6a0a500d167579d679e58800cbb4e41220e0ce500cf1b06fb7c1168100c7c0d8104730be700c7450731fb8e8fd00bf16fbdbe08978e0000000000000000000cdb53deb1b5dec900cdbef243d7760b30000000000000000000cb6793ec6213eac00cb90caca3fb3a280000000000000000000c52997cdf50dbbb00c7320f1f96786a300d1dfb6ae0fd7a1400d10d345295cee5f00d16017c6160d0b300cf7dcef40ad150e00cfccb23d402e10d00cdc5ad97edfe21300cf0243dfb4211c100cbac1b998d4206600cb99749ed3ef9b400c7b160806c7316100c3c58efc72da16100bdd1eff866c6e82⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,88371,0xcb3ad3eb0029f32000000000000000000000000000000000000c908a3b23b4d197000000000000000000000000000000000000c31dc0be4465e3300d1f5a3d7da4305b00cd90a7205dae2c500d165ca32ed26b9b00cd156fd844d419900cfc63c31f0e47df00cb404451ea35b7f00cdeac35904cbaf500c920ddc32f0533100cb6e7f1c9d93bb100c3ef130f129747a00c3960f9ff5fe14f00bb2fe72b92800b3000000000000000000000000000000000000cb31a3386755c36000000000000000000000000000000000000c7fba1a1132499f000000000000000000000000000000000000c1f7c71f0e2b7bd00cf641c4b492c38d00cd87a374035cf4400cdfe9786520728400cd0ea2721ede2dd00cd4533bba047f4900cb37026ad0cf1e700cb615bb12a9d96200c915c1cc04293c500c909b110953b80c00c3c95fc3f2b686200c11ca118d6b349600b9e324fb8f1555a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,90060,0xcbf3ebdd641dfcf00cb0d0c1a5560b3c00cb5f7231468c46b00c96ae03835c02e200c9b33c7fcc43f8f00c7904606a36f59300c7c420318d611e800c54856a16c351a200c536e59620a7e8800bf99d2d975c4a5300bd534f37ef9f7fe00b5a9a27d7baa3ab⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92082,0xc3c50bfae25cd0d00c3d335fd83710c200c3dc83733b0f56500c12170ba9d0945700c14fde93799411800c16a52f837fba3b84b9577cc14caa25000bb8ae4321bdfd5000bd04e0aa4758f6700cbbe9d412d3855300c75ea7d4f01ec3100cb2f0a1610502c500c5cab415710c06500c9651cc0648d63d00c3e2d9ec39a2ca700c75710f294f951700c17b1c7cd9588ce00c3984dec56117f100bd2bb2cdb089eea00bb78e139332695900b33f1e6b772c4ff00c3ceb3aa7966e7900c3dcddad1a7b22f00c3e62b22d2196d000c12a2e07a75defd00c1589be083e8bbd00c173104542504e184b98b29e766d172900bb9c41979a04a9c00bd0d8f5d066b60d00cdd0552e4b2b99600c764f7ad499584f00cd3b0fd48065da900c5d310a5ef0190700cb7347ac668a9fc00c3ec819bd0ace1400c964ad36b4b255700c183d9c9e3ad37500c5a880c3be5ba0f00bd3461806f9c58f00bd87d4e8a01615700b359637a1473356⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93651,0xc112223a486f8c500c11a12e20fc92600000000000000000000bd71570500c76ef00bda78424a23dc9e0000000000000000000b72752f0b86b3ce00b916f72a4f3243000c913b4f1bfcbdd700c3adf345323cb8c00c770450ec97315b00c314c8b5fd0187400c5ac7c42a90e9c100c11f9a14a301f9000c39ef1d2da3bae700bdcb98974c017fa00c10e2e7e9bca96e00b983c12785d71d300b90a78bc277ee7400afa0a2219253e590000000000000000000c11eea04cfbfe5600c126f740c1d17e10000000000000000000bd89bccc395800000bdc09d496b7c9c90000000000000000000b7670306d29aeae00b936cea5bd5b47100cb1ea517770fcc000c3be41f3e63437b00c97ee14c27a10e900c31fcd7a0a9eb4100c7bd7c10ae1398700c12c91ebc9a53bb00c5af681adfb41cd00bde5238db92c51000c318e686d1a8d8800b9a53ba294806e600bb150b165e7008200b1080ac2c8d7430⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨706,94046,0xbd54b82ff8a4283000000000000000000000000000000000000b9f50683fbbf31d000000000000000000000000000000000000b500b0a323e711000c54ce8bf45774e100c1031e968cc120d00c3bbacee2e7dd6a00bf4d5502f060b1b00c302c9d5d82fbf500bd5c314b787354a00bffb15fab2f990b00bb175afa3ca635100bd5224b6d86ca0100b5b0ac19def80bf00b54f669580b434e00abd77421fdc338d000000000000000000000000000000000000bd6f65b29ec8327000000000000000000000000000000000000bb153f7a6640750000000000000000000000000000000000000b54579b996db97300c75a1ddb1c10d1d00c113483485e3d7000c5cd4702818604a00bf63a75457e187a00c50d0e27bc0b64400bd771db459bcfbc00c3079a08f691a3900bb32f675066bddf00bf5f8efbb972af300b5fb7549fb0f28a00b75cb4ff5f175b100ad43c6337cffc9f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨789,94026,0xc3a1c36be260ee800bd561a0af3938e400c3166273f214be800bbbb75c6fbd191100c1442e84cf282fa00b9d4af9ebbcd09600bf3a2d0bf29a8fe00b777af7212682fb00bb91fde070a246100b31631b15ba9c6100b387fbb998f0ba800a96347abcd8fc81⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨478,98904,0xb7341a0bd384d0700b73d734efae0f1000b74397227f3be6b00b38bb913023c76e00b3c54474a33106a00b3e60e321be9e7784ad23d0d3b04e68f00af2319b31157c4d00af7cba7c80911f400bf88b05f771633500bb0cd99d84f23cb00bdf1932f6510d9500b948e859f4bd4fe00bd13cae9ddeafb000b747c6026ad90f100b9fd37341c1545800b3fadc8fee9c39900b7384e486fa60e800afb394e308b057900af5ab3d30d5ac2800a709865816c66d4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99766,0xb38c3b7f61cd35100b396ec74f3bbbf70000000000000000000b10d5643cc3724100b13064927f209aa0000000000000000000a9d0b6472862eee00ab9dbecfc1e941200bbf9432893db10e00b754b7e7368a53c00bb3dead57522cc900b59ea1b45948dd200b9605b1e8e7bd5a00b39e5d35ae700d900b74b38665affa4700b147b149bce7f3000b3b31671a7d2c2a00ad1cdf719b8b34f00abd0c2c0bf60e2900a34f82c7144206d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,99886,0xb105aae5cc274ff000000000000000000000000000000000000ad7c76e3836bdcb000000000000000000000000000000000000a78fda2e2fe376f00b945ecae57659e100b3b3ef7536f2ea900b79a461a51559a900b309ac13326142b00b5c870f3672cfea00b10ae9918220b4800b3af8cd887de1ed00ada355b50dfbd5000b11b1526686aa1600a94427c91a1c7fa00a926c908bf54e66009f804afed8a39f5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,100222,0xb5aa2864dd3dbf300b11a0b0580a46ca00b50b0643109df1a00af55f5ba7a6acb300b32688c2c2e230100ad533c84134c7db00b1106b7f86aafc400a9fc58aba795fac00ad51252f3f8f09100a54df2f8216c91c00a557d1b6810d8ca009b8f8a1cb565742⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,101457,0xa9898f1bba3ff9d00a9959031814b1ce00a99d7281fc32b2900a5e38c41ff73f1b00a715b73224bc01800a72a31d69b2837c849f49352fcc0c14500a150544d25001c300a1b7b4a2e180e6c00b316d3066f9d18b00ad6b461a2c5bf2a00b15830db4af1bc400abb0cdd7990705800af730b5beb4b57d00a9a2d19262d9ef300ad4b3dc2040c2cd00a73730a1964c3d500a9821dc55a9a88c00a1f6f9078b4666c00a19d5e75eebbcca00992d520ffefa886⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨290,102433,0xa5f4150056d902000a700e19afb3c8ac0000000000000000000a346776985dd88100a371d34c1e3bd4700000000000000000009d1547a19dd5fc7009de7269d72226c500af62a02ffcd775100a9c8bd3baa5354500adb25a420718c0f00a90e452482516ba00abd35631f6c012800a705a45ab76ceb500a9a8b92d04a94f800a38ea817ab5f0e200a70bfa289e48bc7009f4d98314ee4b66009f1fcf101adf62700958e833a5429152⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,102566,0xa347a131d3989c00000000000000000000000000000000000009fcdbbe3805ff6700000000000000000000000000000000000099e4ba1d7a6870b00abc43970c94a1dd00a721073bcf6fd8e00ab1514fb65e56b800a556be4a4f25ea100a92ba0612fa664800a34e494943642c900a71309f98d4576f009ffd78cac94272d00a35eae1ea0f017e009b82e508b2923e2009b72502b7c5a4400091d3e02a5fb8606⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102755,0xa924a06f18eaf4f00a372a450b2a050a00a765b1276baf27700a1b640411ed6b7500a580c4d3376195c009fa7edb881ff09e00a35b777a193d9de009d3697b74ee5c89009fa646ecfe860120097986be75812c7e0097b682503daf366008dcb9665ad1ecb3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103446,0x9bf1e75d54dd3b2009d0021f52e2c38a009d04ecbaf87352a0099341aa5e072ae500995e771c9ee112500997669b6188506f00919e0610d6b9d380093ba53efc22c4d10095181cd7293a25500a576cbbcb37da27009fd971a40395a7800a3c5f8e53ce33d1009f14c11da545a2800a1e12c836f784ab009d0819233a04250009fa7a7cdfe8a497009985767ebadc8b6009bed4085957149900953d8028245cafc0093f11456a72d6b9008b5adf885d85e92⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103699,0x99309da0e509abe009938f6aa5b6520f0000000000000000000958896d84eb59540095bcf3f0c494c1d00000000000000000008f067b7ac3a1f5b0091143a4af91c39400a1c4fa27f2a331a009d1d5836eeb54a900a111a01e173d47d009b4d20e2bf1fdab009f22ae55d032bfb00993eaee95eae8bf009d04e3bfbf632cc0095df37749946810009943c0254b941c8009180c9c203b18a1008fcbed5f7bb1229008372a3ae6405a56⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103543,0x956bfefb88f7e9f00000000000000000000000000000000000091e708f187926c10000000000000000000000000000000000008b2556ec496af26009f0812a1998e01000994c83a2fb6fc06009d3f91fe2d2698e00978519bb439e99d009b5418aa9a25b4a009573dd02763d80e009930aaa6070cf52009310058600fe2a200956d1cb64f717ba008d52eff8dab5488008908c756e2eb6c1007d0c8d8515ee885⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103978,0x9b31f0cca3c0500009580886c2cafdbd00996f4c4c58478710093bd3225cde7eeb00977f6aec2e9126100919cd2f0aefdb100095471a3e33f2c82008f10158068a55b700915354d826ef4f40087599590957d808007ff30157f0cd60e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106000,0x8d77325778469de008d8a48a6a946bba008d95174b93931b8008944a29d4efdc450089a156834313d8e0089cefa2bd4a2f02007dab04b01b93a4100830516f1a9c56850083656cbb82d6fe70097550788c822f530091a931b6c02d1cc00958eb759d2639bb008fdc4c1111aa3dc00938ba1bee814d63008d9c746e322c51f00913281c6974389f0089ebcf5801812aa008bf1a98c711751100839e609fa8346690000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108739,0x8969f24c4fd1f0200897afbe48d5c99f00000000000000000008532297ed8c43e700858b8fd97109a3b00000000000000000007941a5f6c19c902007f0d3a3b1dd585400936053ebba59417008db28e328c40722009190846ddd050ad008bd7c370fd95882008f7fc488aecb2d70089864a494ff29d6008d21fdb32c1e5290085c2ab11ec4e0e00087fed12e7b524c7007fab4b0668e20b10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110649,0x855e49dda429c0e00000000000000000000000000000000000081447ef88017da3000000000000000000000000000000000000754bac75f0ee526008f5816b15c7616b0089a53be2e610ed9008d80642f5bf44c70087c104914da0e7a008b69ad7201ab8ac00856b7ec6dffc2c800890e9e706c7c8f00081956d9ef335fc20083ebaaa13d546d7007b41daf1ddc803f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111928,0x8b44c746746a91600858b9f3e4277157008966327db95f6e600839fa4136fa07c600874aa09539a27a200814716c0f0e91620083dce5830d10320007d449cab7a3e16e007f880f10b9b50b500718c821d90fa3b90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7602860141060541885221329020386167566748534958897107924904675943

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

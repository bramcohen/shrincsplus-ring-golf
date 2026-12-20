import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,31⟩
def factors := Factors.ofNum 5351 10066 6042

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨580,65538,0xd5bff5bb67a2bb900d5c0b41edc0ed520000000000000000000d720fb3558fdb4000d7238f415df46d20000000000000000000d73c4d9cf2b818600d7501d726f7e5b600d9051396f137b4600d3fb8d4ce1b44e900d95c77fc4f080d400d552dad7f7c9a9300d9d06a0af88a5d800d5c135d4b944f8400db3443996887d2600d7253218f39241300db8fe300f85332300d75c3d739b97eb900db9d13a5a4891c500cfc5d346277fa890000000000000000000d9111634421595500d9118b2ccc749f60000000000000000000d96026473dbd26c00d963515142969090000000000000000000d9809c7b913085900d998f48c5451e3500d75dfe7188e307600d735990e0414fa500d7d31c446f77e3100d79d4903d3373ca00d937208ad4baa0e00d911daddd0450a300d99c750f84a31a600d96553f9495e4f700db09ab17dba030a00d9a7da9fc5120c800d9fe9ad2d9da42100d1d47826b12c400⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨734,65538,0xd715b1c8f8d2de0000000000000000000000000000000000000d5e3b3b83d7c678000000000000000000000000000000000000d38e91c74a9381500db18735343c7ab700d701a3f45a215e500db2f80f092a9ef600d714d67c27c664300db3a74213fab83c00d7169d148dade1f00db2b3fc665af77e00d5ebfa7174ec4e200d9bca2e4991283400d3e08c765d1405d00d3e2ff672caf6f700cb9938c97a58c6c000000000000000000000000000000000000d9528c618051822000000000000000000000000000000000000d92697ab9b2401f000000000000000000000000000000000000d5e1d7cc95cf30900d97c8f7dbacf01c00d93a50e02e323da00d99c73b011a4b0000d951a699c9886a000d9ac145b9f8a01400d953ad808f69e0200d9988830d2c3b0000d92bad5f163b39d00d92f367b3c5dcd800d72349b22a7d9db00d337af9a985422d00cde32c713130185⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,69741,0xd97c02acf14796800d927c94d7c1e16500d95bd9a5929183d00d90939116a3c32900d925b32056a0c0000d7a4f8741f282da00d7b17fd379e8ceb00d70dcc486ee337800d5c90b82eed435d00d354f42a764a51a00cf20c28ba22003e00c9332ddaa68cc93⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨388,77789,0xd55ef64987a14df00d56669099fd56e100d56b4d5631f9fe800d339de88cf65a0700d3600538063879000d375c22473952723ecb4c0a06df187b200cf122f466024b7700cf7bbab4de7b95200db9967fe649f6fa00d757746aa45414000db4bea9ea463ae300d70fb3a612867a500d9e4dac3f75eebd00d56ea2850a9ae2f00d92ca37c6de0ea700d3838d717d702bd00d5fca666ff5a23500cfbc52d2d3894dc00cd8b176ecb712c500c527af70c642c4300d55fdabbf200de200d5674d7c0a34fe300d56c31c89c598eb00d33af7aa9eebb6700d3611e59d5be8f100d376db46431b3d13ecb5807459c0603400cf13fb5f5c04e0d00cf7d86cdda5bbe700db1abfb4542f62d00d75831648d1781200d9cc892f5815cd000d7104e5ee0f517a00d951ae3f7cfb45a00d56f86f774fa73200d7a579804ed3b2400d384a6934cf641c00d567cd8fc6c7ad400cfbe1eebcf6977200cd0b76d3c236fdf00c52aefca6d9167c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨619,83489,0xd3055c0529c214f00d30ad691060f07c0000000000000000000cfb486ad71af42700cfe72387e80e8020000000000000000000c7eed1b10d4186d00cb48e4965db99ab00d96f9fe06e4ae9400d52c3e8d03c8e8e00d91518ac55347c200d3b827e6554a34300d774fee414db90700d30ea21414c681900d5aa0be26fc7ab000d10453b5d419db100d34e1ba2717562b00cbf3a9aa8687ff700c9b090758c9ead400c147fd573d1d30a0000000000000000000d306bd92f5ba93c00d30c3ac3056d0970000000000000000000cfb767a33bd737600cfea1b078ce4da50000000000000000000c7fd27bed7d2e0600cb4c500ac860fb000d7fe4b03c350b4f00d52d9e3ba69304c00d7828c09b6d8cdc00d3ba40dca40f76800d7051af4bb1b5da00d3100812c50d70d00d52c0315ef62a1200d105d69c525f1ad00d1d9f1bdf2947ef00cbf76bda77b17f600c9338c00e83a65100c1494afae7a586b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨659,87135,0xcf65a210fc6c5df000000000000000000000000000000000000cd21ef45ba26e6e000000000000000000000000000000000000c58eb19b5b8339300d71891f86025d9d00d1c2aa60098a6db00d5947cf3969c6b400d13b1292990ceb000d50216e7ba32f4400cf6bed586517eff00d314457414d528500cd3f35032a8b87f00cf86cd627bc665700c7c62ce31fe3ba900c5e004af960561f00bd27aa0e8df7170000000000000000000000000000000000000cf68890234b1734000000000000000000000000000000000000cd24b09dfb6f2cc000000000000000000000000000000000000c59903635f9081b00d586a02c55bc67a00d1c5eb3dc7835a600d51b14110c2e6e900d13d6f5ffbed79a00d36a9b37fd3fda000cf6edae8333969e00d186aa40ad582fe00cd421131933f1a800cf16bc4fecd555700c7cbd34893ff9fa00c559193ed7dbbec00bd2a69dbf4c4369⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,90009,0xd30c964649647b300cf3439043461db700d17796544a4a99900cd9e0e85590843b00cfc9b2f7e55566a00cbc0d9bd5e5370400cdc96741c100a2000c95c899b0cf602600cb195071365693c00c33b20f85d9091900c1459cf6fcde3f800b7a0b8329431d09⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨601,93018,0xc7cccd7af3f819800c7dcaf8a9c0db4000c7e71e039cf23b900c502b27d895c2ec00c533fb8ba66410600c550109246939653ebb8951c7293d21200bf0f76c80d8044200bf7103abae74f0c00cfe6d8b914d485700cb7cc95e423413000cf4592b4d2c558d00c9e9304616b19e800cd74fda480f7beb00c7ee3963a66c3a700cb528a3e83925ab00c561e2782c5ee9600c75709bd0e7b84d00bfacb7496191f9b00bd7bff3946b466c00b50cbe66f0b3d0100c7d0bdcf458032400c7e09fdeed95ccc00c7eb0e57ee7a54400c50614ae14f690500c5375dbc31fe72000c55372c2d22df803ebba9176784fe30100bf14b7a1e96859200bf7644858a5d05c00cfdf051c5bf5b6200cb7f63521a483f300cf4282f8062637700c9eca5041d1813f00cd73a2a568e1e0000c7f229b7f7f453200cb556c8ae8a8d3f00c56544a8b7f94b000c7657e07ce8611a00bfb1f8233d7a0ea00bd862d256ff338900b513c50241915c9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,95569,0xc3ef5f06d95c75700c5000b10330a42e0000000000000000000c11c470d793188200c151e4fc701caeb0000000000000000000b92aa5937ab0dda00bb52e854dcbd01c00cd15acb86ebcc4f00c7ad8101d27218c00cb694bd2aaef8c900c70bf7f9477246e00c99227be6a17fa300c505dec5af0853300c769516b7a7eff800c175b95e50bfaa500c3938ee1a2b85d500bbf4250c850b22100b9d725f58b97cf700b13c42950f10e650000000000000000000c5011306b3f264c00c5097a3c1f86c0d0000000000000000000c12c0a38c49d7cc00c161ed99195c3b3000000000000000003eb97ff2af848964800bb70ff289cdbd9900cfe0086796f036100c7bab16e359de8600cf384c1230d0dfc00c7148ab775c454400cd5b9d6a8f2489d00c50f55e306c2d7900cb3850e8aefa16500c185ee0bdb1a49f00c75cd3d8f8eeec600bd099cb23e5a62300bd974047a69150c00b16c7622a2d5043⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1260,96789,0xc10f3d2478b9aa5000000000000000000000000000000000000bd55d668575379b000000000000000000000000000000000000b5d396ea13bd6cd00c92deff2b0fc56500c3d08a67834cb2e00c7847f487908e6500c31ecbcb7049c3000c5ad1e53b178aac00c116760a9a5602200c38310e110bb7d000bd8acb3a744e15100bfbefa158f97c6800b7dbd8d05c3547e00b5f8420574746af00ad2e95e3dc4b9e2000000000000000000000000000000000000c122fcfd74d7116000000000000000000000000000000000000bd7907ce4836166000000000000000000000000000000000000b7404f26892449c00cd04fd0fff0b9d700c3eb9c3bc6a866300cb4fcf255cdeb9400c3309adf89cd3d800c972ebdec7bf15500c12a60632be418500c74e926f0abe8f900bdaefbc3ed355c300c3825b9af30669200b9161d42da8156e00b9b3ded1471141100ada93fee962b571⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1436,97276,0xc916d2b091497cb00c10e9024169abb000c764e6500e4b32f00bf4eafc41918b7f00c5874a4bfdc380800bd46b4eb0cf072600c35af176628d39700b9c8c850a0009eb00bf7bdc9f70749ab00b3fd4172555b07200b59e670c6e2538b00a98612ce81a72d5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨841,118660,0xbb4028344a1a50000bb4d0b87b983cb300bb55826edda1da200b72845d9922125600b75f643433287a000b77ecc1753bf6833eadc57a885e8f0f200b11dc28a809759e00b184bb85b46d2fd00c57efcdf6c634e800bfbd16f2f1f8cb600c391f277656805500bdbe9fc267c6fda00c165e34d6616b2000bb5b46bac06ff9900bf0113725385feb00b792b9ea4debec600b9c1a43fdec602700b1c3c0a98668bd100afdc1aa833b41bf00a5d0cc274ae10eb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨288,115758,0xb74a56e0df9b1b500b756a8dba36bf9f0000000000000000000b3490ee9cb0377000b385942d8e8dd1e0000000000000000000ab2cf44fc54ea0800ad58b9dae5f815f00c16e7bb47f7491000bba60ac65885bdb00bf8a43e39217c5600b9b2f4abe77889c00bd6ad687e16525b00b75f44e5eb43fa300bb12c009569cd6400b3ae00c5c9c386400b70d7e5992258dc00af01634f99b865d00abf4bc29a13992e00a1f97d7811e9187⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨317,113924,0xb366e5568770e02000000000000000000000000000000000000af8b2575ba04f7f000000000000000000000000000000000000a7c1b0fb7926ed900bd6f56144b04ee700b7a70808fde140400bb923456c3b914100b5bcbb6185e199d00b97b112f41a33fa00b370fe9352456fe00b727014aae7c05a00afc756568295c4200b329a0821d006ae00a9d860dd9169a2a00a90e1ace9774c56009dcda4bfb920eff⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,113100,0xb9800ccafbbda5400b3b84ea10dadb0500b7a72375582c73000b1d1a3e84f2af7600b58ff2263dede3c00af81b8fc21776d400b332a4bf4a2c27300abc0b23cebdee1d00af20b15c6116cbc00a54e699a26c5f8200a3f6fbb4480575400994ed1ffc5e914c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,113890,0xab678e42e9ad66f00ab753475067f52b00ab7e2b584f2d5c500a74667f78ee8e5b00a785dac453f213b00a7aa01b15394a353e9d8f19ea5cc309700a119de670e3c9d600a18163760c068dd00b5972611c64a40800afcd898678474ca00b3bba9a4ea8702c00ade10fbdf15158800b199dfc7ab8edd000ab8446d62fb21ed00af2bbe7ae98021600a7c0f28965f63d400a9f2468b7fc352400a1c0be545b410ee009fb3099d2d108500095b21460c846a6f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨264,114965,0xa7730597b12d47600a7808b26eed7b590000000000000000000a35f5ef486beff900a3a3dd2a7f04b9900000000000000000009b25d32de8990f0009d5862598f6958700b1a68a7643a78b300abd97de544ebff700afc89b8f336af8b00a9e9bbce6f3d4ea00ada43741865a9b100a789fc020afd0d000ab38b075c7f2ab800a3d1a705e28380700a721f33e72931f3009f0128b0d7472a0009d0153a661d5e730091f3f5a55b79946⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨289,115261,0xa38cf96b42c5d550000000000000000000000000000000000009f9f93e39f73fd600000000000000000000000000000000000097c2f812d5c20f300adb58028540a44600a7e6a3121db934a00abd86dddd4a073b00a5f7c36e5e56f8900a9b4c784888d2df00a39830ec491308100a749af5f2676527009fe2a0a6de4913500a33d3e328d438480099dbfb47fccb2b200991be282e1c10ae008dd1a5e72b3ec71⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨317,115425,0xa9c9b7d6d3ecddb00a3f9527328ec12a00a7ed6a927b9137d00a30513275833d2400a5c67cbd5ec9f7b009fa4137dfdbb8d500a351adb1557f4d9009bd5bbc6cef1c9f009f32f4da0cb85960095538359d14d22100950b49ede5d9062008955e67e695af76⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,116502,0x9b8300b3270ac8d009b91de1937f4f1d009b9ba16022b9e40009755f525c39532b009798617efb95eea0097be3a57819b4ae3e8da3d069336edd2009121df7c750dae100918af8bf9c20bce00a5dfe65db68bdbd00a105e18d0926c3500a3fed7f043b07ba009f0a678ef3f7f4d00a1cbeca455cf2ac009ba2481dc0e633e009f4726a81002de40097d63e893321918009b08fd64fad316a0091cb4afe30f5c48008fd456957e229a20085c7bf2efe730f2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨226,117489,0x978da0bac7e5a6b00979c3f7ed616cc900000000000000000009370ce899b3a1e80093b887ee8152af000000000000000000008b3902d9070cd9e008d65ec004e7243a00a1ebf6ac024fe2b009d09be81cc4833200a1040f9918e0281009b0cccb2d0e7ba0009dd3e22e6c006b60097a67525abf6125009b545fdda4e28670093e87a9964d23150097353b74c51c343008f0992adb93a706008d18494d701c3180083091de60caf461⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨252,117563,0x93a91e7b2e306d40000000000000000000000000000000000008fb5b7faffd003600000000000000000000000000000000000087e2c4d2338fd50009df8ce8e71e9c3200990f23171aa498f009d0b3effc2fabe60097132e6fc2bae2d0099e47b3fdb0e0f00093b53100476ee66009766dc5fa8fa334008ffbf9b20269ae9009353ea5e5881c500089f223f470555300089370591c3e33bb007df34d177dc3440⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117504,0x9b06a131762d4140095187c7d4981a070099162bedc0c0e2b00931cca8241953fe0095f7b9941fc032e008fc29fe7770117e0093707a0e5dea366008bf16cdfdc99e82008f4b7bcc02de25400856c5f594cd255600851c1ece6add92300796a2171089b2f8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118142,0x8ba63dc3ffbbefd008bb581d6f848897008bbfb1e4545c39600877c377a1f0ca180087c00f46af93f8d0087e669a6df3b164007dffba9e9386e17008151de76226facd0081bb0d0bfb12a570097108e2c1ca4b8c0091226eb7e0ca06700951e38a6d829940008f23856ce3cb91a0091fdc294d9da2a6008bc6710697e31ab008f67d16c8f757b00087fe84060c3cb23008b26160c6f22e500081fdc31c1b9136a007ff0017637b0ad00075f9bf6eaaeab0f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118463,0x87ab405dc327e610087ba9af46b45f970000000000000000000838e4bdb936eb0d0083d986131ded93e00000000000000000007b0af40481b204b007d77f89a475e43600930faee54e8aa19008d20b3a3604d87e00911ca3c4982c432008b217989e1302f8008dfcb8db9b668a70087c52e27e1f4bae008b7047b41495b720085057c61b8c0d2300874e116ce2a1429007f17b2dfc39136d007b6f937d5064402006bd5c3e61c5e637⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118156,0x83b6168577096420000000000000000000000000000000000007fb83f0bd2ac9db0000000000000000000000000000000000007714bc4d68bd160008f0ad968ce3db7400891b84a76ec5ac8008d18929ab0c3dfe00871db4a654aede50089f91e3e4f957e90083c29694101e76a008772408e7f773300081011a1c00021d5008354620ef6b2b190079bc5cbb239f095007196fa7f0b0d7bb006387ad5865c51f4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118084,0x8b072a9100c7628008517ab024f1c66a008914665e39824ab00831927eb7c21e260085edeca46699618007fb4aa43613ea1e00835f5a21272a801007bc60c0bee8ebf9007f209da2644a31f00734288491b7fb3a0067a48158292398300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119488,0x7b5dcc0bb8be7f2007b71fc8baffa0bf007b7d6af7903c17a0075dd8eaa7e67eba00773c20efb95c0af00776235a3163a12e00698e88d229e1ed7006de75907b1ff99f006f4d954316d7b900085fe3c1e9f2bdc200810dbcbebd0660800850727f38418850007f08c8c1b7196f90081c3a29e4db4456007b8534f8a171b34007f268246d42776500777a44657f54bb000796dc67ee3dcbcf006f82bc9d85724dc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121724,0x7732546b24aebf50077431f688c485a20000000000000000000718c723e5b0ec9900730e22375d9b6cd0000000000000000000652c316ba8fc7aa0069f689ad3063b1a0081d52ede8fc7613007bec16826898b5f007fda1c358a4b0000079d7ed7a627ac22007d8c4b38ecd15b200774e3eab09376800079fc323888f0b1500733a6b1879beeb300755a04f7cbe58ab006b8eca775f438450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123413,0x730eb800ae9091a0000000000000000000000000000000000006d8183ce0b0bf5400000000000000000000000000000000000061358cb8bb0b924007d9df3dbe698bcf0077af8b487a04ee3007b9c72e9412cc93007597a974b05c26400795374742132b7600731ad6d3d5d08e40075b0147918c82bb006dfea341ece2a78007138840959b98d200672c62de0e3d99b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124665,0x79631b94818a41a0073708d68d8f828200775dd54d3432cba007157aa10f7fe94700751b12cb3fdb687006dd06612393c5a800715d66e6c3c2cab0069711af70f76138006bde8d54ccf4283005d720f3ed3dcf3d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1891151188192979798383867557027851034243362165672041316507754

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

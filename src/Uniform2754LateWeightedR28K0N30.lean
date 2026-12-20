import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,28⟩
def factors := Factors.ofNum 5432 10352 6137

private def p28 : Recipe := ⟨0,65537,0xd19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨575,65538,0xd7cf7c3855ce39f00d7d0ec5f2dec55400d7d1de29cf9c5e700d901846d9d0060800d90743996594a4f00d90a89da361835c00d727730d69e7d1500d7842a59644916400d7b67cb554a00c600db32cfcba43184300d727e9a22fe37d900db899000da8900f00d77a11f0b407e5400dbec6d801d5821a00d7d282e4ef227d800dd26662e7893c7000d90c9dc71dceff900dd399d9a4faeed600d7d548d1bf8351700dba0ff53ba83ad200cfb86d049f617cb00d7d142b4609750500d7d2b2db38b56b900d7d3a4a5da6574c00d9029c5f589ff1500d9085b8b213435a00d90ba1cbf1b7c6800d729ea44760ca6f00d786a190706debf00d7b8f3ec60c4e2000d9a7b9bacc400f500d728f3071c63da800db100158d8f66bf00d77b720b355fa4d00db54b42488ce76600d7d44960f9eb93d00db97c9a890e93ca00d90db5b8d96e90500dbb014608708e3100d7d7c008cba827000db09949d05b575b00cfdc7bc52d62c44⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨739,65538,0xd7b946395dab50200d7bc174a9e7b25e0000000000000000000d74ed8ca39d59ac00d75b1613c802bd90000000000000000000d32b5ac78e78b3000d3dd7d538e9abdb00dd05f0c8a22765100d7d9ad4ce4f434200dd0be8fc5da4e8500d7df5a688d2843300dd02f902c4f7e8200d7be04175cdaf9600dbc46f4d479b5bc00d762f54ea5cd00900db2d302c4a0e26800d52fb83256b072700d3ea54a2099aa3200cb98fa89e5f07eb0000000000000000000d7bd22cbc95164300d7bff67dacae8090000000000000000000d75249458231e4100d75e91c7cd5205e0000000000000000000d3335f5712f995b00d3e6444fdd19f5a00db6ebe1e5bc1b4100d7dd4eb0611d3de00db77e8e55605b8000d7e336dd7f4d4bc00db6c3603317b8ed00d7c1e514ae0d06d00db3f310c5b2f14600d76678219adfb3f00d9a8cbb7fcefafb00d534572f2c298dd00d348e27433c852800cb627deea6bd5ca⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨395,72224,0xd5e873fb7330677000000000000000000000000000000000000d51c0ad37a0eb3a000000000000000000000000000000000000cfa20823609412400dbb6cab08d29ef500d77a6a27a9f477700db818feed987da700d74629515139ffa00db3674fc0a8f49000d5ec7d15d76ff8200d9b0fdb1a76880e00d528f40bb3f699300d7a8ed8ab95c75600d151b962a36897b00cfe1e8adfd3835c00c720ea4ad336c04000000000000000000000000000000000000d5ef35f3316516c000000000000000000000000000000000000d5202502474c449000000000000000000000000000000000000cfa40c34d5c5c0f00db3611ade63ec9e00d77f289ba40077e00db11756466e360c00d74a6cf9b0929bd00d9b9e2e04fd60eb00d5f3475cc29d83400d935b8b4b307c4200d52d28a73fd56bf00d730e0ace90c40900d153ea90a4aff8d00cf4ae4c19fa9dbd00c71348dc6e0867d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨501,79610,0xd9545bf1e012d3900d59419e521c488000d90e97d9980f96800d537807e8d04daa00d7816047b4c0e8600d3954ff05a63ebb00d5cf7d63af4133900d1915c15093d7f800d36f7547584441a00cd2b5677aef502e00cb13c0191d4347400c1b9efb39e6fe3e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨569,85434,0xd10062385929c0200d1078e0c36e88b300d10c43c44b3c14e00cd652b2207c975400cd9dec59ab9932600cdbe42e66cd38343ac53996be326824f00c7e8b633817948d00c951049abd0478800d7978d9be100e1700d349e3ae7e57b1300d72a999da66e95a00d1d402185b5c28c00d58006e84da042100d10f7937105cc1500d393dc211dd84aa00cdd2c82bc41145200d105ac94309279400c989ba5cbaeb2fd00c746ebe3e1c0fa300bde92242ccbc68f00d1011d8e8df0d7f00d10849626bafa3000d10cff1a80032cb00cd66aa7f1dc8b5200cd9f6bb6c19872400cdbfc24382d2c323ac54450ac068257700c7ec261fae9fbf300c952bc90d397b3c00d7235d9a61cc8ea00d34aa8816ad553e00d5ad60bf3e52aa100d1d523cf11f343400d51576b493e23e400d110348d4523d9100d32685f7a0cfd9d00cdd44788da1085100cf8550c8868a75600c98b7252d17e6af00c5dde5d2e38f99600bdee43daea6b1bf⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨651,89660,0xcd3de53f4f5f49200cd468f61a77f3db0000000000000000000c9b7150ec8d650400c9f993893b9888e0000000000000000000c1caaf13cc082e600c526c7fe82cc6a000d51ce5b4536932900cfc46c1be3ab07400d38d5e9dbf5bb4f00cf30b5f4770234000d1e44ff22f1fc7800cd4c9553a16ea4700cfe8d10219a479100cb12eceecb9296900cd449611dc7c57900c5bd649c556d51400c37838c1c2b81eb00bb11df44e4639240000000000000000000cd3fc0a9c871bd700cd486f21283df110000000000000000000c9ba6c46336c3c900c9fd097caac43ef0000000000000000000c1d8a42412973c100c52a31092c5214c00d398be450ca7f1800cfc6a9dd63e6cbb00d31ec2cd48ce60000cf32497ca5d5de400d15f07997d13dd400cd4e7806b54c60000cf64fdf1271db9f00cb14b1a8e4b2b1d00cbdfd78cab452c600c5c12096c6fabb700c315e78e89d32f700bb13faa1838c96a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨692,92018,0xc98224c10b4443e000000000000000000000000000000000000c714e4782214cdd000000000000000000000000000000000000bf6b38b0fcf68b200d16981774b1081100cd1c042a3b9ab3900cfeb77bf1189fb200cb74a3339a36a8e00cf237d3f8210fc600c98a980b3268bfa00cd1eab409261d2b00c737ee4f2155df700c96fbadc6ae9e1200c196710166a8be400bf9e7cc17c8b02100b5f20de6e5ba578000000000000000000000000000000000000c98599ee92c8e54000000000000000000000000000000000000c717e882397a3ab000000000000000000000000000000000000bf75dc7fd826e5b00d103cde46526ccc00cd1e3d19f2ba3eb00cf6355b3443aef800cb77ada0d20ef4800cda7388ec9b469100c98e166ebfdfcd700cba32f7e62737f800c73b13229f425a700c90fdd174dc597800c19c547ac563a4900bf33bd75933316100b5f8bf5076d1eea⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨754,93586,0xcd38c071e62e5cd00c956d5100d53ec000cba3ddf6b21730b00c7b89c0818eef8000c9e6cb5812cfb1600c5c25e190deac2b00c7cc8cdb329d2c300c345f235b7490d200c50c97df576884000bd1d4a4aea1faf900bb208b7254948c700b160fea494c6d90⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨564,95473,0xc1b7bcc6ee6015f00c1c7ac94a8931d700c1d224143af08a000bddd4de832b332800bf1cbe3355ef59400bf37014021327d53ab562dc4e63bdde900b7e677566ccd47000b94b8bf38519f5c00c9f7c050b36229a00c585c447d69291400c947d231787a7e700c3e642ca8630af100c76b8fe01a907b000c1d9459a7121ffa00c53f0c2133aaa2100bf47ab74fa464a900c13a48c5bf7425000b98198688456e1400b750725690ab5b100adcb511fb91fc0e00c1bf1cbec57b78b00c1cf0c8c7fae80400c1d9840c120becd00bde9901ff2b691a00bf22df4f35f108b00bf3d225c01342cd3ab59cdd1046810d500b7f9059c88ec30800b954d31693296a600cd3aa1196749bb600c58aec7be5e2a7100cb997f07dbc6c3500c3eceedc21bc9c200c9c62450a82eca400c1e0a592483d62700c78e895ed951fd300bf4dcc90da47fa100c3889637440f4ce00b98adf8b926655f00b9a4455331e68c400adeacace5cd96f6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨849,97139,0xbdcd84f624c087d00bdddc49918ce2d70000000000000000000bb02ab4d57d309f00bb348c4c5fad06d0000000000000000000b300a9627a2332b00b52cde18fa33f8c00c70fbf8b0abd8f400c1a177f143b7b5f00c55bb3abf2f8a2e00bfffb161d9e8b3d00c37b8de02c231be00bde91adb441438300c14e6b5aae3ed0100bb55e3789a3e6c400bd6de379a300f3b00b5be5c82451727800b382f45873ea1b500ab0cb79237786620000000000000000000bdde40b8bf6124200bdeeac046fbd6ab0000000000000000000bb10b82366970d800bb4316ee42f9510000000000000000003ab356fd330155ce500b549582d7ab73fd00c95373fbe70299c00c1ad53479382d3e00c7b25487a219a4e00c10793923dd4f5800c5da1e512e223b300bdfa20053d98ce700c3a1bd09ddf866700bb64bdede2e274b00bfc90c4e492588600b5dc9652d4b39af00b5e35cc91d8b47200ab48bc84c32ffa3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨973,97766,0xb9f162751d4070f000000000000000000000000000000000000b733adacf104b3a000000000000000000000000000000000000af90efdcf38c75300c31d78b80b0856c00bdb55a19cdc664a00c16b825bf14f12c00bd0b0713d6fee2400bf8c97485e2412400b9ff1c44488ebe700bd610ebb5cf6d2800b764a5f3b2d3aab00b9911acbac61d4100b1a354448ac708600afac6b2b87b082300a5fa96afdffda0c000000000000000000000000000000000000bb0797eebe1a4c5000000000000000000000000000000000000b74de3c243e509e000000000000000000000000000000000000b10c326aae7c21100c5649873a58802900bdc9d99b5e860cf00c3c6136e69860e300bd188b2ace65f0500c1ef66595dd87ee00bb0e9f40fea2d4500bfb9052efb3831100b77fed555a229db00bbf509c0baec93a00b1de9fa25c90dc600b30b941f7c0b7a100a74e471c25dfd4e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1195,97923,0xc174625189f5edb00b9e874e6e37f63700bfd951b275a44a400b92b78e355c072200bf012ea4107fc3200b720402bd02111f00bbc34d35fa8d2ac00b389ac7452e1fca00b7e672dc860247200ad9b58cb863f42300adf5a1f04171fe300a32186acbdf986d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨694,120739,0xb51f5bec940d21600b52b4118c4fe79d00b53311143b9e34700affdc01d91052a000b12fd3e2da12ac500b14bb859da724443aa756a9fc5116a3000a9cb9fa318aa0a900ab3a3efdbb91f5c00bf6f214e43d530e00b9a399a45e203da00bd7a3d6091bf1fa00b79cbd02ccba5ff00bb492653edf781900b53863a750217e600b7cb5cb04ecd2fe00b15d6b6f168470700b37f38469808de200ab6deba81b4a10100a9660752766c7a9009f5a0fe16214d4f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,117461,0xb120a494b27aba100b12bd370be6843c0000000000000000000ad13be249ce682000ad48d4c84cd4fe00000000000000000000a3cf7e46a2e24d400a713655634c053400bb52c452eda1dc000b581860f80ec03400b966b96b7e4a7ce00b3867c02085379500b74371fa9e7d09300b133a4e2d51e0d700b3dd3362815004300ad6c503045b21c800afc1b7349ae625300a79dfb8e89f094600a57fc2f82c4b5ca009b7dd36c46a7291⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨309,115443,0xad3255cacd57f4c000000000000000000000000000000000000a9458be3bbd3eba000000000000000000000000000000000000a15b6fc02cd3b9a00b749c35bee6cc9500b177918345a540300b563e6e06354bd600af84a753afef2c100b34947efe64421e00ad3b533649971b600aff4e238535cc7b00a979b06c2f391c900abe99462b0b81d700a3778c063e5607600a19ecf015eda0c600975bed61cd01c5f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨333,114460,0xb34fd33fa3ce6d800ad7d13787c42c1400b16d45ccddf394100ab8d64fb8f1139b00af53b343408214e00a942cfa310dddb300abfeba053dbbaee00a56d61b61f8971300a7d46a25e003a25009f02b8ddf8eba90009d8169bd9e09b740091eab6794632922⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,115094,0xa5277e2642d37fb00a532ea70c06782600a53a6b07f6c1ac700a105e6325056dc700a13991029dc110c00a1570177dc455163a973425fbbd3611c0099b54a8f2a11cd5009b2abc21f3ca70f00af5c1c7e7f335f000a98700eaa2fc20d00ad771710f518c7800a7929578f377bac00ab55a58d3b9bedd00a53f87844494ae900a7eaef6a5ec6c0800a169afd58dee1e800a38d2aa49b6fe6f009b5bc00c9f35e8300994c210c826af40008f4cd185aed7f2b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨227,115999,0xa12cb2c0072c91e00a137e3a55ef41ee00000000000000000009d16839c188688d009d4dfa03a3d0a35000000000000000000093c8061e83fb23600970bbe967748cfa00ab621b68043099d00a589c602c37be8700a97b073f78d710200a39315e99b9d49b00a758abf705e7d3900a13fb4745b3a7f700a3f970595f396fe009d73108e76d430d009fcaabd2a986ad600978f52f17ffc6e700958dddd7a9bb4af008b8182263f217fd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨254,116133,0x9d3dfc77bc10b5d00000000000000000000000000000000000099470ebe34951c1000000000000000000000000000000000000915e4fbf97d449d00a76835d46ad50c200a18e3164540532100a581dcb8cc167b5009f98a21cdbb170d00a3612e95c904e74009d472b5192d721b00a107655813768c500997d0bb681c8bb4009bf329a51b6d3c50093721b421d85ba90091b5d8c2fd45394008766c6fe5fc92d7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116139,0xa372fb5d4a31381009d979badff3ce4600a18d509e877ab3d009ba23850305fcbd009f6b092afe5912e00994d401cf9fadda009d0b4102d2549c20095702930941305a0097e0fd1732e72fe008f07338d4f2e920008d8c4edbd4410740081f94ddc80811cc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116809,0x952c308fe5006e30095377ab34308a6400953f036ee2d5d4100910775345475c95009139abafbf4e42c0091560e9744119b60085c69b4842d48680089a0f197b8bda1f008b1c72fd0be4942009f771b8ec092d8400999a7cf5f7c4591009d8d7726e21ed1e00979f4bdcc8c9a43009b63cdcae0502ae00954400b353362360097f5ba35db97348009167e57ca9ca25100938f319a17d5e99008b4ca32ef53994b0087714eaee396aa8007906edab10ad169⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117459,0x91229749ced3cd000912dacfa3d6314800000000000000000008d0268adf24f6ce008d38b7cfeb045ec0000000000000000000815d3530cad77b70085a14f117d39169009b699b17e87763000958a40bbdcfc90d00997d462ddec5bc400938d3a62b6b3840009754fa96618418a00913551463f684610093e947eeac47ef1008d5c74a5c408f4a008fa9040f285705d00874eb4eb76d1db0007db8d6f22f4e723006f714fa0eb27961⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117507,0x8d205f2b540c3db0000000000000000000000000000000000008912be51f4250e40000000000000000000000000000000000007d584df0feed3d300975a7ae737094d8009179ae6a7b591af00956d7a7abf551a0008f7cfa7e758680a009347af9e46a3c2d008d2921bafb69d57008fd87ead0e62ed2008946bd53a5c957c008b9ce61b6748fee0081e569fc3a8324f007380e47f533acf000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117764,0x934b338bda486d7008d68af812c9613300915bee2050df57b008b69b8634adf439008f345208c025683008914302e71a38b9008bac8c13745b97e00850fe9fef0a3a9100874935cc27b4cd900799024fb04724f80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119473,0x83a1f26faf9a01d0083bb7c87c48152b0083c9f26ba0355bf007f019d7259e6b10007f5e42859df9082007f8bdee1fd66098006fee6f68f46a71e00752e4f5b3338ea400759ddab41a0d39b008f351efc5149e7100894e8a3030f13a7008d3ded1c02195de008746522c030e638008b0d03fab77e5970083d3ccd02e805d600875235d7c7df6f5007fa8af71edd17cf0081696c618a28c9f0075dfcc711431beb0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122084,0x7f574634c6f2f11007f6be06533921fc000000000000000000079759de761b6136007b0e90afaeae11800000000000000000006b746df70ce9b2d007137bb8c7c375c0008b0fc43a2e59af20085235663cab4d28008910c3dd550b4670083144dc28f5721e0085be7cb5e7c88b3007f7982693854d190083103727d8f6c73007b421b7c3a45b7f007d369e31259a5e40071eec0da0f2df010000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124344,0x7b18bd121170f650000000000000000000000000000000000007543cdbab1c3717000000000000000000000000000000000000678009a7dfb82440085c5f98421e9201007fe2b92c2d139d80083beb4cf20d131c007dbfbffd05e0f6900816463ba8962169007b2707957e0026e007da84df54b9045d0075d0e1f7c716b4c007900db4ec87e372006d74ab4f7ada6f10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126326,0x816bb830713baa1007b8005d7e1e447f007f5f808fbdfe03d00795cc717da4b0e4007d10e81ad97913d0075b8bd6ce18c9e60079371bae3de8cd800712177c6ca534e7007370ea0b8d202150063cb1bb7eac9ee60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 146035719464113099874156756737302783834145186519625602799820694

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

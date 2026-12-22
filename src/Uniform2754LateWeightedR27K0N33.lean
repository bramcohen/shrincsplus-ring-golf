import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,27⟩
def factors := Factors.ofNum 5314 9934 5998

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨550,65538,0xd5c08f536fe592000d5c14db6e451ab90000000000000000000d7216450d7ecf0100d723f85cdce3a930000000000000000000d73ce5899286c3500d750b55f0f4d06600d9056c678a3fd5c00d3fc38bc29788cb00d95cee6312571fe00d5534d36ee0e3ce00d9d108f03fc47ac00d5c1cf6cc187cec00db34b021ad9f4ab00d7259b3472817d500db907f15e1968a300d75cd5603b6696800db9e1390e53be8600cfd59258db3cb8b0000000000000000000d90dcc011e5ae1100d90e3f70fb99cc30000000000000000000d95beecddbdc79800d95f0f352f2169a0000000000000000000d97c288e1b0c26700d9942ee58d8ad2600d759dd026000f0f00d731dcc84bfd95c00d7cd98ca85b364600d7984c71f4f6e0800d933752cee768bd00d90e8e167851f7600d9979bffe60d09e00d9610b1d7c9ffd800db069678e63c91800d9a2e2f4f97512100d9f93b40c7ff91400d1deabb7a3b6430⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨699,65538,0xd716a5e74beb985000000000000000000000000000000000000d5e5cb5940f4810000000000000000000000000000000000000d392c8a90ba168800db19441b2e7acc700d70264f29c1983600db306d70552aedf00d715b101aa4dba100db3b7eb1fe964bc00d7179180502f05d00db2c6a50cb8207800d5ee14bee83083b00d9bf342b0eedd9200d3e4dffbb9deabe00d3f5db6e178c19e00cbaf39aeac02a9e000000000000000000000000000000000000d94f2b3ce8f7ac6000000000000000000000000000000000000d923e8000da2722000000000000000000000000000000000000d5e0597db0cabb300d978a8f83ca76d200d93705a4d9f971500d9984734261416e00d94e2a40df3a51100d9a7dba16c319bd00d95048ef471330600d994bbc83a3092500d928ee40a8205ce00d92cf284a46795800d721f2d301fa92c00d33fa983670256200cdf63825b47b98a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨512,69716,0xd978e0322486a3100d92558b2b5e37dc00d95925f2cea068c00d9072fc230d58c800d923a8f655ce53700d7a231df668f97a00d7af28dd9a7e5f600d70ca8dc40ce64500d5c8564e2db28fa00d35676caf662e3800cf2bf60d1126d3300c9412c5599590bf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,77733,0xd55e4d57f31b69100d565b385872564200d56a8f9044f496100d33ab2b39aa821100d360b02d52d7c7a00d376559ecaeb99e40cb553126cff095400cf151837c40b58500cf7f1b5522c841200db97482b63e4f5800d755c23da604b8700db4a7dc6f9eb49d00d70ea37cda6200f00d9e3747766e2cae00d56ddf1efa4c89500d92c7b85ce5bf6f00d38412057e1f0fd00d5feed598e1c61600cfbffcb2572ebb100cd9ad0972f005f200c5320ee90000ee500d55f26c7ee4115500d5668cf5824b10600d56b6900401a42500d33bbeb6a54f6ff00d361bc305d7f16800d37761a1d592e8c40cb60ade8590390d00cf16d118025e1fe00cf80d435611b08c00db1594419092e4900d7567616aac4eac00d9c48321245b33600d70f36b2bbf343a00d94c41bfe2c8c2e00d56eb88ef57235900d79fa9fd66481c000d3851e0888c65ea00d5648c04f2b706500cfc1b592958182a00cd124f8c1e522ee00c5354b679b6f493⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨606,83409,0xd3061b144bfaaff00d30b91462bf599a0000000000000000000cfb7c14dc9ddcc000cfea53ad636394a0000000000000000000c7fe6e62d78055d00cb4e03afa2a9c0700d96f3139d238fba00d52bffeeb9cbfa400d91517199d8d9ae00d3b85ef913c556900d7759de40129e6200d30f59b753d20b900d5abd00f8e7909600d105e7b4087e01600d350e8f71869f0c00cbf9dc3a999844900c9bfe7e9e237e5300c15483b9fb0661d0000000000000000000d3076b45a77cfe300d30ce3fb245355d0000000000000000000cfba7a81a4cc31400cfed225dd2d37290000000000000000000c905baf5e94165400cb512fd230b5d5300d7f6f980dd1ad8d00d52d4f36bd42cda00d77d6f2975bcc7a00d3ba5e788bb6cdb00d70214a37f143e900d310ae22c9615bf00d529421fa8908f000d10755dd7c7c0ec00d1d7862d78dd40000cbfd5b79139b2fc00c93a93e042d603300c15556b75609a0d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨645,87044,0xcf68346d82ee57d000000000000000000000000000000000000cd253b93faf7dd7000000000000000000000000000000000000c59c4827dbde0f100d71972fcc4d930b00d1c4426d5a283a100d5963f2394e571400d13c9d8576f36a500d503a762af8a87700cf6e80fcfc099e100d3169cb4bcec54a00cd4292952724e8e00cf8bbdaca8dada200c7cf1473ddbade100c5f3568707b11b700bd367383c013eda000000000000000000000000000000000000cf6af3787c70fc1000000000000000000000000000000000000cd27d029e04be40000000000000000000000000000000000000c5a57dc4b0c05a000d582ae989e6377f00d1c75bdd59fdca200d5188dbd7110db300d13edc6376e373200d367fabdc7556e100cf71465393e1d7f00d184c056f41121500cd45409da5ca13300cf167c5e525dff800c7d433ea322b3d600c56259034aa596e00bd3730ad0375472⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨706,89915,0xd30b01b9a5da40700cf3674323b373d000d175d349fe94ff900cda199696bea0ce00cfc859c4a8ecde500cbc5ad46d82c96700cdc9414eda7f59500c961b1cdf36065900cb1abbb4613be7700c34586e0d0a21cf00c15135cf492391c00b7b9b4fcbbd1328⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨584,92918,0xc7d42dbe6f5e2b100c7e43b869cc6c1f00c7eec6b68b1db2f00c508a57b9972be600c53aa938e5fc8d400c557289e4a2650b40bb9ca57dae3486100bf19bc15a432ddb00bf7e80fc768dd9c00cfec34e0ed307f500cb81254f1a62e4b00cf49949837de77e00c9ef85c0577561400cd7a55a665c671000c7f5f5a6b7d774200cb588967903c73700c5693e03dac9a2d00c76020d87c053b600bfbc2ce799b9a3400bd9180f8a8af12500b51d6db32d9b25400c7d83180085a97400c7e83f4835c32e100c7f2ca78241a1f100c50c1af9a5c686900c53e1eb6f25055700c55a9e1c567a18e40bbbd89403e46d0400bf1f2e204556d2200bf83f30717b1ce400cfdfbe1698235ca00cb83cb48f13a32700cf43675c05194da00c9f30aa0f5412b000cd75647f820e2b600c7f9f96850d3e0500cb58256a2bd409e00c56cb381e71d6b100c76b3a5517abd7e00bfc19ef23add97d00bd9830506af4a0900b524e3e2c42614b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨557,95448,0xc3fa297802905bb00c5058e74eed2fef0000000000000000000c124ed4235f9a6c00c15b81d2d7204f70000000000000000000b93ab374937e0d800bb616ce7365c2e600cd1a02e6c8f6e9e00c7b471105c6826b00cb6f81e5fb49ac600c710ca3b185cd8800c99a11ba3b6150300c50b77168db991400c771e2f14743a6a00c17ff98d185752300c3a07ebe021e0df00bd041d7daca44ad00b9f39b5027dadcc00b1516e78f0861350000000000000000000c506c4c2ee3387a00c50f4a5e01d29c90000000000000000000c1354118985738500c16c1ca6c0f4f640000000000000000040b9931fa3a2ef7b700bb80e932af5ec7e00cfe2fc5820ce60100c7c2054619163fd00cf3ab4842846fe800c7199efc02b13a300cd5f26de31893cf00c5153b1839303a500cb3cbe0e0cbe76400c190c16d47463a900c764a78845602c800bd145f0871bbe1700bdabd3278ba0f2b00b18541aac676a55⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1244,96641,0xc116cceed2d6e03000000000000000000000000000000000000bd623494ff24af6000000000000000000000000000000000000b5eeb3440dbc10200c934423c5520d5500c3da9205924487a00c78d5c3b0ca71c000c3259d3d5d429de00c5b824b121754db00c11e27942056e5300c38eb037e739c3f00bd984b1d8fb1a5800bfcfc772158764600b7f23d2514301b800b70d0cdeab302f500ad4532bd7771b8c000000000000000000000000000000000000c12b5472111be08000000000000000000000000000000000000bd86fa38dad3001000000000000000000000000000000000000b752309373b1df600cd07f8181a05b5900c3f698573067f5f00cb5444d2b0bdb9b00c3381344c0e323300c978e7ab8e5eab400c132dae2659105f00c75567f65f08ff700bdbe185d790778900c38d2512395f88a00b92386fa0460dc600b9ccc9ba9a4f55f00adc9c596ec5a258⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1409,97109,0xc91ba7915d2700700c1165d75ebb784200c76bd1bc651643300bf5927ac789824600c5901404445b3e400bd525028fbb783e00c3644c1fb5e6fa900b9dc784cd1b59d400bf890ac28a59f3600b50e08dd82261f500b5b985431be14f900a9a93f81231c2e6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨822,117832,0xbb47ebaaf1448cd00bb54fdd222630e600bb5d937a7db953200b733cca58dd768400b76c8051b4f928500b78ccf26bc23ae440ade82c048e81ec200b12ef528680c91900b19b67dccd1483b00c57e13bfebc8db700bfbf78b1124a4e200c393f30b17e748100bdc487fd08d82db00c16ad5666d2c97100bb636cba58a025100bf075ebaecf639b00b7a14f8659aebb500b9d3a7be1eeaad300b1ddc6de6add4a300b1017d4bbc1922700a5fdfb0743ea97c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,115022,0xb7553e0d0a4561500b761cfdabf051a70000000000000000000b358dae9007fd8900b3975b1e997e4990000000000000000000ab4666cbcbf0d6300ad6fcf845d7cfe200c171269dd9b06de00bbac78d28f303a000bf8fd5df5ca5e6600b9bcc813f7084bf00bd72f7aba52771300b76a982966bcbfc00bb1ba44fd550aa400b3c11841e73000500b71a0654a11e2e000af11a3dfcbcab6100ad113d473bb331700a3178bd1e22ef0b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨309,113233,0xb375c8d7c80800f000000000000000000000000000000000000afa1225f057194e000000000000000000000000000000000000a7eb2f5029d4e4800bd757b196eed44900b7b17b5d42abe5400bb9b975966a0b2b00b5cade2a084bac200b986ed3b2f47fb900b380276897be28000b733097419a198500afdf8cf0de68a3600b339a7dc11a487f00a9fb36b6ac90fc200a92a13bdf3577d4009f039e5839fe06a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨332,112429,0xb98a046ec286a2500b3c75a9bae01cbe00b7b4e4ffec33f2800b1e4d1cfed948a500b5a01bd3aa9a84900af95386bdea1dbd00b342029bbe8ef1e00abdd80f33f90bd500af33575bf60818700a5706955442e0b100a51b704ce72cd130099895ffde46d4e6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,113196,0xab7e586ab95440000ab8caf3d6a4760a00ab961a21a793e7c00a761826fe04fff400a7a5081129353da00a7cb812ee5e9b90409dcf4f4ae83f1ec00a13c427f56763f800a1ae4ddb85d4f3700b5a59d217f1269800afe20c17bad47db00b3ce834fb4cbf4100adfa0eec3be96ce00b1aedb96cdb1a8100ab9c84a7de58e4900af3e93ae4d1d8bf00a7e3eb14425f5e300ab0e4f846cc91af00a1f419a92ee89c4009ffff85795dc26f00970878d4ffc26d7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨235,114190,0xa78f8ace9c516d700a79ddaa98f5f43a0000000000000000000a3830341334c8f900a3cc655f3e7385700000000000000000009b5c2290ad65610009d8939354413f9c00b1b994f5b60128600abf39858875e38c00afe0c2a559a859500ab04742c44bd07500adbea0d82521a4800a7a7d84c8c2a0a600ab50888ba9eb35700a3fd6fdcbe0cb9a00a73ed3eeaf44282009f22c1e7719b054009d35c010ebd2f1a009335c39ec909a76⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,114381,0xa3b14435c1384660000000000000000000000000000000000009fd04dbb4ad44b0000000000000000000000000000000000000990e863554c24d200adcde67ad839adb00a903a39212bb8e000abf70256cb55d6700a70f3d31246527b00a9d60806424e4b100a3bd3f1ab1a00e100a767c4c741a008400a10c56bdb1fdd9000a361e986fdc91d1009b134d94691e98a00995aac0abe7ee63008f269641b375bd5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114435,0xa9e8bb69aef3c1a00a510f7ddfc89c2800a909ece722b0a9800a31cf2e7e0b827f00a5efbf5590d15bf009fd121f9ec5629700a3762970f542263009d0a301520198f8009f5ce25e94eec9d00959ab553a6949ff009540a112d2d35870089b42af75f320ea⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115136,0x9bad7001d5a224b009bbd31e75c1ab74009bc7b5ec6c9365f009786f5ae694560c0097cf91c922866bd0097f89e0674c1151008d71d46f054b8ab009149174f2e4cf250091bfa60ba4ac74c00a5fa39179e0393e00a119902c7617b9200a510689a40d134b009f21b6ce470a53800a1f1597e5705383009bceaca9d118c59009f67a5f6683908600990934f8afb8952009b2a6348d35beee0093056bee220366b008f3c6ae463598c0007ff73240daa58c6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115823,0x97a7c6fe8945e600097b77b80eb1066a0000000000000000000938759fe88b7ebe0093d6a582b8ff8760000000000000000000891faadaef7c83b008d4a7971d6ceef900a1f25eb904270d0009d142170dcfd4e900a10abc91cbdfc86009b1acb832caa35a009de62282f8606570097c24d9bef4d583009b65331291d89b000950566d476e4871009741e9512379be7008f07ed910572b5b00859c5677c797be600777ede7ac8d0f40⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115922,0x93aba9a3153120b0000000000000000000000000000000000008fa5441468b40bf000000000000000000000000000000000000851bfa98ff89db9009de711395e98b3800990dc22ff751222009d04a51f572da9f0097146663c709b4c0099dbc2f542ac0100093b840ad490ab3400975e8af93dc6378008ff1db86d118e1a00933b89691b127e10089808261908812d007b89df3d216ed9d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116258,0x99da169c2ed8c300095063e522802c220097f8dd92be53e3c00930ad9d33c6717d0095c6b881a59f407008f9f52b2eacfecf009342243bce80456008ba3d681974deb6008dfaa4fc0b4687100814a09010183a2f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118060,0x8b3e4d074d144a3008b5180eadeb50f0008b5c604f4a33f9500859090e00246ab300870fce225ae5d1e00873304575716ed4007797ce240795e0b007bf2af3e5f9fb66007d5557c9e0870f10095c15f2b6705b1f008fedd7eff05b4d60093d3f934137af97008de82492d48e914009191d1cbbbdbb36008b63c8db53fdb16008f00e4a52ca74af00874943153770a00008918a9b6c86675d007d8bbbadb4b0ea10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120779,0x87077a01ed17f6500871712ab2a70bf800000000000000000008125701adcb3f9f0081a6fe69ad82140000000000000000000073332d1b0a9fd400079011d2c9bb561700918fe771b62b1c1008bb31fd970c30e9008f95df3520cc94f0089a18b9e48ce19b008d507505eddd32800872165358a204ed0089a050f450a1aa30081f6b94139e10650083e6171d6f20397007998115029f82d40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123120,0x81b1ebb900d13180000000000000000000000000000000000007d00cc146a6c52b0000000000000000000000000000000000006f3cc02069b4af2008d5126e4a50b31500876bbd9d6a02f58008b4f2e34ccbf9bf0085550fc4cd8825c00890e9d74e5efbfd0081c7afbc31ae810008546d5115e36ec8007d6e252b566f69a007f9504614830fd00075335fb3e61eba10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125125,0x891047e6366fda5008323a3b794c0d7d008709c7d689b571800810bb38a20051140083a1a115fa520a1007d571aea500c7a4007fe337688045b530077ce07fdf92f881007b2493c1e0c18f9006b7aaafe68ebd820000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2341114536294599524958362109500816223364137241394614381028442829

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

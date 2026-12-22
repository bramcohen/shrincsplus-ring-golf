import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,29⟩
def factors := Factors.ofNum 4291 5303 4473

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34d1917bca7bb9000000000000000000000000000000000000d54d1917bca7bb9000000000000000000000000000000000000d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨62,65538,0xd57bc0d55ea10d400d54dd210cd288cd00d5fad29342e6f8500d5bda142aa1ec4800d751b0117295c0d00d7276caa29c721e00d7c03b13fb29a7c00d7821fbeeb0699000d9221037daefdf900d7cd608fe27107600d91eddc5856ab0900d1d537a4cdc8f39⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨51,65538,0xd77a944df60a07000d77d315ac7e1c9f00d77ee8c47f3e20200d73d82df925a7d000d74b294b723589c00d752f05e4bb5d1f00d1e4b781e5594aa00d3f98107c28130100d54429ce1d29ad500db7f62a49382d9100d76048c2eebbf4200db9fd0e9718456f00d77b807e2943a8b00dbb0a40a36f39aa00d7801422fcc19da00db9f6359103c55800d757dfd50fcefeb00db3d8e977745a3400d56fde1b53b5d0a00d5edc090c88b2bc00cd6ef90a2715ea400d776d5143a220be00d77972210bf9cee00d77b298ac35625000d739e80bf85402d00d7478e77d82f0fa00d74f558ab1af57d00d1ce60c63926a9400d3ee55a9ec67df700d53e941f321d05100d9120bb8d89e30800d75d074d49ecc9600d929a52ce0123be00d777ee9dd28aa6100d9363328211fbc200d77c54e940d9a2800d92a9e847ab160f00d754450175c884800d7c83c12b91047900d56a486c68a928600d34faff7037d66a00cd5a734411e9af8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,69298,0xd5fc0a48a7b666200d700753f0bfd51e0000000000000000000d53d8da8fdf884200d54ed56ca729c9c0000000000000000000cfbeeaee6aa114100d1806e9621ddf1600db91a91b934b11100d75f6543b3ad58400db71dfd0cdcddb700d73e7f5397928f400db3c3bd6f3da41300d702213ee06cc8300d9de25cba5d209b00d55a0c9e91ced7000d90cca575d8648900d3005329065a0f500d300fc3d6f6606600c9cf01571054e650000000000000000000d5ef8ad6f6273cb00d5f45ff51a02c9f0000000000000000000d53260bee161ab800d5438384a8ef4210000000000000000000cf7aec9668aa53400d15cb70c3db802400d921f8395c6b82800d7586f5159aab2400d90bd9314b6dbe300d737c432c242a1a00d7cb619d067e78200d5f7b0665dc0d1a00d75ccb77b6fb80700d54ea33d544e28f00d588f47521b23ae00d1dbe14614c3b5200cf6e6d85a58226e00c93bf706cc58ac0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,76932,0xd3f17faa66990f3000000000000000000000000000000000000d30d685451e1f03000000000000000000000000000000000000cda6b346d285d5400db067e19a4c165700d5baee039d993db00d9b1c46ce3d6a6800d5660f9b117944e00d946b6eb741b56500d3f6781caab056b00d7ab06c67f55bb300d31bb02f843d2e800d5907d30b9112a000cf433927909e33500cf5283bd4e7809400c708e00d96a0577000000000000000000000000000000000000d3d6fbb2467d976000000000000000000000000000000000000d1efe3c9267e9db000000000000000000000000000000000000cd4441578298b8c00d77da5b3825657b00d5aa769c5ff999b00d73c9e7fbbe150a00d556e51f995515700d5de8d7fc4ece6200d3dbd8bc86b231a00d53a55bd7dbf24200d305e3b2abee92a00d327e11d327123100cf0dd3724876eb000cbe9082f844cdf800c554047558dde82⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨184,82633,0xd5748ddc76b008e00d388faa89885eaf00d5200dddfdbcc1000d3234245a98268700d3900be883ce43700d16a042ed45cb5800d1db3960ae1d8be00cf56bd61620d27d00cf85c25e155173300cb03c67538912dc00c915b83c0a9e73300c1424d1fee854ef⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,87129,0xcdc710821ab1fda00cdd3dff3f77514b00cddc49cc6bfda4500cb3fa7a68dc72cd00cb701ed3b9e5d7700cb8bbc445593b3c00c3715df4900dfad00c5db069a680635f00c73ded9bbb7365200d57ad9655992a1600d13026a4653d98f00d51050b39049f4100cfa72abfe4bf1eb00d357c2e028f452b00cde20532f552fe800d165382820647db00cb9d4247ac92ef800cdd6e65ad6ccb8a00c76f249971e4fc700c5cb6e8ec61edb800bd6a317f68fb95500cdc82af415298f600cdd4fa65f1eca6600cddd643e667536200cb40c030767ff6100cb71375da29ea0c00cb8cd4ce3e4c7d16ec378fc7903da5da00c5dd8fb48df1a3900c73f3228ce691bd00d3ec7d5b8e1df6d00d130c6e3ebafc9300d36404c0950c9c000cfa80d7583c598200d1c38ce11ba489d00cde31fa4efca90400cfd971de15f341000cb9e5ad1954bb8d00cd3daed8296e7e900c770692684dab3200c52522ae56bea3b00bd6ecd796eec49d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨414,90304,0xcb22953caeef98000cb2a49c2642574f0000000000000000000c7a0a61f6c22dc500c7da9b1fe0eee4e0000000000000000000c1330296743667e00c33c5d299bacae800d3058051c321cae00cd9de5817ce777b00d16ac17fc05be6900cd157a07a015e8c00cfb9914f06773b500cb2fa5162b5ccdd00cdc1b70aa1a297f00c900946dfb0a67000cb36494efd28ebd00c3c3de2df2e952a00c319bb8f6c69c4200b9bdcec4efa77410000000000000000000cb23e027379770100cb2b97f0f5d05270000000000000000000c7a2b055695ed8500c7dcbbd38b467170000000000000000000c131f85f418a27f00c33dd7d7f4f912d00d154cd0163a838700cd9fa215b171cba00cfdb8431a41c83200cd16a5f5615e64d00cf22987e028e6dc00cb30f57e52d64a900cd2a0b2c1a4f59000c901abea9ee9cd000c99f88f35d79f1d00c3c5960a943b00e00c17a68def0c02c000b99e3717a78ae1f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,91834,0xc7724b463edbdf4000000000000000000000000000000000000c5181e701730b87000000000000000000000000000000000000bf0289f6eef105300cf521101d2db28a00cb09b60a00d05d700cdcda1bf2566e1000c95ec17b112945200cd14d9fe1abea6b00c779eed692e4b2a00cb16ca6e95b33d700c53785aab7c46fa00c77afc8a1e372d300bfd739d1bb7b2a900bf4e3f281af52f700b5d83eee237b077000000000000000000000000000000000000c77475e480af3e9000000000000000000000000000000000000c5199294f95b61b000000000000000000000000000000000000bdffb97716a182300cdb91be83f5d24d00cb0b56d48a705e300cd2ee6ad264304900c960dd597967e5200cb6cace4ac7829300c77c1ff79b22ff300c9719877491d6ed00c5390f2afbb1a4400c5fb0302d1a52cc00bfd6b4ef47c078500bdbdca8343257a000b5acf25958fec47⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨546,92767,0xcde5c0251d6cadd00c753338bd9fc43700cd47f02527c468b00c5ba120ae1e76ea00cb82b7b8334083b00c3d1de348c12ab400c9794d1796e987100c16909d2145e79c00c5db046a2d3e84300bbac54b390178fe00bd95fe35d97e75500b1a71b59e4b13bc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨770,94021,0xbff4a3c15fe856a00c1028ffcc1fd4cd00c107f9d8d4ef62000bd35937e1d2783000bd68a113fac78fc00bd85b7f312f99ca00b58baa892b7edcb00b79ea87e9b5711300b911a021e33c8ad00c9077e87f82938b00c39a3a7efa70ac700c75deafd3d7458c00c3062232e81ee4400c591c08f338f61000c10baa061ebd1b400c37769d297fda9c00bd982d77943f47800bfb260a99bb2a6500b93a33113ab053a00b794199bea275c200af50860b0b7d6ea00bff4a3c15fe856a00c1028ffcc1fd4cd00c107f9d8d4ef62000bd35937e1d2783000bd68a113fac78fc00bd85b7f312f99ca00b58baa892b7edcb00b79ea87e9b5711300b911a021e33c8ad00c9077e87f82938b00c39a3a7efa70ac700c75deafd3d7458c00c3062232e81ee4400c591c08f338f61000c10baa061ebd1b400c37769d297fda9c00bd982d77943f47800bfb260a99bb2a6500b93a33113ab053a00b794199bea275c200af50860b0b7d6ea⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94924,0xbd24e64f2e8adcf00bd2dd52e623f75f0000000000000000000b97f81b499f71a300b9ba61bb37425300000000000000000000b327c7e0aa707a300b5183db094268ea00c533d5ba00dd15500bfdd53b34523e3300c3954ea468966c200bf2e973ea07dfe800c1cf72050d3ea9500bd340e8ceaf4d6100bfb875b09b6a55100b9e19ce1547a3b700bd1857643ca3f8f00b58a20052518f8000b5018a589ebfdb400ab8992409e334a10000000000000000000bd24e64f2e8adcf00bd2dd52e623f75f0000000000000000000b97f81b499f71a300b9ba61bb37425300000000000000000000b327c7e0aa707a300b5183db094268ea00c533d5ba00dd15500bfdd53b34523e3300c3954ea468966c200bf2e973ea07dfe800c1cf72050d3ea9500bd340e8ceaf4d6100bfb875b09b6a55100b9e19ce1547a3b700bd1857643ca3f8f00b58a20052518f8000b5018a589ebfdb400ab8992409e334a1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,94934,0xb961742173fabe1000000000000000000000000000000000000b5f9d08a3bbf8b0000000000000000000000000000000000000afe31cdc1146a0a00c164d6756243fca00bd14a38f8b7ac7a00bfd6aa8b74978c400bb5fe5dcaa03a3400bf0ee845412192200b9699de95f0a1d300bd052e2769acaf400b71bcc0d272266000b953e68399d0c7f00b1a2c35b4c2431b00b129ccbf8d8ca8c00a7a418168518520000000000000000000000000000000000000b961742173fabe1000000000000000000000000000000000000b5f9d08a3bbf8b0000000000000000000000000000000000000afe31cdc1146a0a00c164d6756243fca00bd14a38f8b7ac7a00bfd6aa8b74978c400bb5fe5dcaa03a3400bf0ee845412192200b9699de95f0a1d300bd052e2769acaf400b71bcc0d272266000b953e68399d0c7f00b1a2c35b4c2431b00b129ccbf8d8ca8c00a7a418168518520⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨584,94761,0xbda03730fbfae5600b942eb104712dc600bd12dcfc526f30500b79b32e250f038f00bb3c096cc43463f00b5a4ae4c23eeeff00b92cd0807cdf55b00b33cb5b6e8e70af00b57475dff23301400ad8177ac6f801c400ad3dd04233771aa00a382cfed10e5c11⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,100806,0xb3035619c07b3e600b30be4d6e0d908900b31183a768520ac00af2dc71c73016fb00af5eed9dd7e289b00af7aeef4de5d4ce6ea758395e92255cc00a97b40eb04fdcc000a9f8422c5c7feb500bb67eb451d4e0ac00b5e965431ebfec400b9bd9175482b4eb00b5236ef26b4404b00b7dcb80ca1f445500b31557e89e3003500b5a02a70b3ac1e700af8cb45cd1085cf00b1c7ab0d9025ec900ab22619a9a1aa8600a98c6afc209026c00a111135cf1ea7c1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,101871,0xaf328adf65f962400af3bcde191637fa0000000000000000000ab7a0fd64f5d38c00abb30ae4a77b11c0000000000000000000a516ab3baf063ae00a70182b8637c2b300b7aa773ad3d7ded00b31e60b6e0ad46e00b705b889e7dadd100b15298bf6b5777900b517602e89f359000af4241ec23bdcb100b1f117331ba19d300abd90072633730500af29928b6a11ed400a76bc6ebb62635c00a705e6fbdd63018009d59dc0b8252041⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102037,0xab76db74124b45d000000000000000000000000000000000000a7f7087e6a066b1000000000000000000000000000000000000a1caa066e2ef65300b3fa1618be2c7e500af5138d00a8abde00b336b139f10f7b400ad8f843a4b4c94d00b14d7749ee7a4e100ab7f5dae90f277d00af2c3602cc0775100a919967b35491b200ab6d8fc45e49e9000a384ea1d469ae0200a337569b68b465d00997a658a91e42cb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,102207,0xb131202e9a611cd00ab92e3d35237d9f00af75d254f9b427c00a9dc2140ef16dee00ad8f52b99c565d100a7c54e2c874cddc00ab618fc220b2c3500a53e70799b2ff6b00a7989ed747a12a5009f7226780d58383009f54b0827092cd500956df01f6b8e8c1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,103236,0xa3e9cc259797c5800a3f9d6903fd82b800a5022fc52de729300a119d4bec3b0eaf00a146dc3f37fa7ad00a1608475cf22c1a6e994b1cd370521f1009b63db18a4f8847009bd67040571fd5700ad72af53779310f00a7e2628f61c508600abc06d9364bbbba00a718cd138a3cccb00a9d57403155a85600a505c67c857834000a79230601d6071b00a170cc69acaad2800a3b48876849402d009d0e483174195f9009b8bb14c6a302ec00930b20bee1289ff⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,104008,0xa124f3fa651dbf200a12dad0cc5eb79300000000000000000009d67348165815a1009d9bd66a39e43c600000000000000000009711c452ecf0dbf0097ed8ac5ccf6c0f00a9b8261e67a6ec900a51b7ce2b1233dd00a908c82607e89b700a348b834a21520200a7158fd63f070a500a133c0d0051c87600a3e699a28d9c3c0009dbee2f0fabc00100a121654b2528dee009958f3d777e136e00990ad1252025436008f5925f3bb6a6ea⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,103945,0x9d6b3349aa77b8500000000000000000000000000000000000099e542c47a11ba200000000000000000000000000000000000093c910dcbfc8dc100a707004b22eb79300a150c5f347b831700a53d42bd2638c23009f883b71553ef2400a34f401522673da009d7347e98bf9f6900a12a238ab448531009b0ea93c6c12961009d696a22eb85bab00957a51ff2eb88c40095420d3fbaa67a7008b80bdf8bf678d0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103947,0xa3403e3b03a4d05009d96e99935b0a1300a1821bf7d67f231009bd991a5dd3904b009f96d6eb49d2b400099bdb744e11c0df009d64a8a6de9dc1c009737f8a6c2646f300999bfdd1742f887009173ea839cfd595009167424937c2eef0087617a8eba06086⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104534,0x95d9cd42493eccf0095e8e6c2fff057b0095f2fa6769128aa00930e9a1d97c7cba00933926b7368ea160093513487109ef5c0089b6437a58386d5008d43d955f6a8eb6008daf35621112490009f791179a3acc4d0099dd3e579b7b18f009dc1e48c0785da600991210872195adb009bd14ed449df56f0095f9a6b94cb27db00998a3e0c4f195830093605269ba64b060095a6d405ec6ed8b008df34d0384a7a31008bd846097af3036007f65dd91cb64a4f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105117,0x93063b193af4b2900930e73bbbcf715300000000000000000008f30eba55eecfbf008f628d5dc9bef280000000000000000000857605a4037c3bb00894f0524b3eaa69009ba0aee813e7b38009706c2c5b9fddb40099eea94ed0e011e00952c78d744b27380097fe794d5f1940c009314190ab1d34960095b5785e8f5ad5e008f831ae6091ccda0091eca24a70ca29f008b033818fb159870083f2e4a9ecb3f4000779b682937c372d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105311,0x8f24219ffe307fd0000000000000000000000000000000000008b5f711001a494600000000000000000000000000000000000081761159e293b610097c859485fc172300931f880ff654de300970e445aa3414b000914805f1e45892d009515e1c03abf968008f2b51f0eda48a80091d73f5bb998f4d008b9241672b2abda008dfbc4d8dfe520b00858722519367edc007b7a6b0e5706b1200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106063,0x93ed103098d1b92008f35bbebbfed968009320ed32fee0387008d5c8c1efcb47550091225f417225ca3008b32fe1f4c69e5e008dd21d01139200700876c9e356a644430089a93fcc47e765b007db2bc1f21e31d80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108363,0x85f991a03b2ca0c00870afa78888ac4c00871303dc163254800816e278ff9883be0081ea6286bd88090008313c5dc629a1c600750c96989376dbd007948716f2320cb60079c1a13de5d0e80008ffdf2a707b009f008b3d6f31cbd3f93008f222cb46683a950089584ece573b3f5008d136fc12bd7e860087187db906c4c1700898a761ebaed39600832717977e586530083f772649f36520007b04a328b1f3e450000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111552,0x81b6c79216c3c490081cec0016f6090200000000000000000007d1f6eb5cebc982007d9179f0285ea2b00000000000000000006f949fc775e31c4007552ae25e82c31c008be5bbaf9e89ecd00872a9ae3426a752008b0b80e48df06e900853803d80e13e740087e5f683a5f3aeb0081dea1f88c6aa5000854dbc02b220cbd007dd7af55c2e2012007fca4b25f5a43a100770cc2d646bc7e10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114153,0x7d79e1422d002cf000000000000000000000000000000000000790b6eff89d27480000000000000000000000000000000000006ba13c5b62be16f0087b036711a67c0e00830709bec82adfa0085d09dc7df4003900810b9a97481b668008399d864cb0e2ee007d8b35319db3600008112ef9717a16e800796d3a54e3c7853007b9051fbc4f3f51007194e26d74aa1e10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116116,0x836e7530d9d3add007dbab05e765ee7a0081829fa15ad282e007bb8eb8f7ee728b007f4c3b278e93eb40079397644ddcc25b007bac8f751ef95d10073f38a2f0b7da4e00772b7f16026f2bc0067f2cbb87acea0b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2044286328203022852510228631951778629187391350744093869674598910

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

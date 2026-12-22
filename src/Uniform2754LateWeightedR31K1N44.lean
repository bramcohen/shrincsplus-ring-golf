import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,44,31⟩
def factors := Factors.ofNum 5022 8796 5623

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨337,65538,0xd5c72c0f080db0f00d5c7ea727c79ca80000000000000000000d725f17fdcc95bb00d728858be1c014d0000000000000000000d7439272efefd6100d75762486cb619100d9093a939edbab400d501c9a0a0be4af00d962029be80a0d200d55836a1b30740800d9d7de142f6bf8f00d5c86c2859afedb00db3961edeb5e53900d72a2863775de8f00db97591e9bd91f400d763824998cfa9300dba9abfca6bcc4100d1461be71bc94060000000000000000000d7e3779f18085f500d7e4440c21a9f140000000000000000000d938053966db1d400d93ac9efceaf8740000000000000000000d9568560475d95900d96bcb28a1b6f6d00d736b36027f304c00d711fa35266943b00d79eaadd25a410900d76dbd74e93eb5500d9143cfb96d1e7e00d7e4cf52478f72500d96e6a04fe4d60600d93c8ba909755e600d9d90a08cfd299700d978d005e3f0e9800d9ccefb18f67a6000d32894e6ae03f23⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨439,65538,0xd7216a191d6032c000000000000000000000000000000000000d5fdb1a76c6f573000000000000000000000000000000000000d3c40704dbbe2d500db225bf67e1ef8e00d70acf95177ea5d00db3ac4fd271160200d71f433e5bdb01300db4739ad5473ada00d722590788264d500db39b0c0811a2d600d7030c58402239800d9dcfa168f38c5900d50bb03e5963d5f00d56c5ce3690097b00cd679ec02cae995000000000000000000000000000000000000d9335f75b4dc340000000000000000000000000000000000000d90e6056406287a000000000000000000000000000000000000d5db46a88a982c100d9584546ce0b76200d91b92cf55634de00d975bed8482b02a00d9313c6d477660200d9852ef1a28a8f200d9346001f3c1a9c00d97612e563560ab00d912e3272ff840c00d91c0703109a46f00d71a62ac8bce3ee00d39ba597f50200600cf7128d079f87c4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,69431,0xd96058463585e0300d9124af7d3621ea00d9447ea9929969200d7ef738b17e736700d914d4a7866f7f200d78e914e6130ff200d7a0977fe290bc700d7070e37ca37e7200d5cc97cf9e7c1f000d370ad725db78c600cfb9e8a6d94e85e00cb03f05eeea939b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨335,77095,0xd5603555033778e00d567429c3df0f3900d56be443f36762900d34ca6b7dc48f3400d371d953897178700d3870b2db25c2a856cbc051cf748116400cf3fd2f106bf48500cfb1f362fd358ee00db8a4fd0257d75400d74bd9c28e1250200db434a12c75f16300d709e9b9483343d00d9e0996b21579a300d56f0c0b58910d700d932d1bec7b086200d3947e3ad01ff7f00d713aba591d3fbd00cff7cc18226a2f700cf39f2b531e2d5200c5cce8790399a0300d56095b462dcb3100d567a2fb9d962db00d56c44a3530c9cc00d34d202283825ef00d37252be30aae4200d3878498599596456cbc5a6536c990db00cf40a6eae0d001e00cfb2c75cd74648900d9dba1c737c877400d74c28a308b77b500d9879dfba7f91fc00d70a2a69473f71e00d9241ea881b997200d56f6c6ab83647900d7771ee40fac4ce00d394f7a5775963900d553587d8b0099300cff8a011fc7ae9200cd6cff1034e345200c5d092a78a70973⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨500,82496,0xd315e830214a57900d31b53116b352b40000000000000000000cfe9f063c4af44a00d10eb5f33b142240000000000000000000c964cc7066e138a00cb96b3f37178d8800d97412f71fc62a200d5314108996769c00d91c7be46798bc900d3c6c1b2f91447e00d786f30f003ce5700d31f130e941ae7600d5cc39c16c05a2a00d11fba114a7727a00d37bcb71f87705500cd29e12c1fbbb3a00cb4e6b61f86222400c312764bf5fb2a20000000000000000000d3166e174b72d0a00d31bda15d865f210000000000000000000cfeac8aead98b5400d10f26f6a42b6750000000000000000000c961f186b8ed0cd00cb96a969423e4ae00d7c2eca0261b86000d531d519dec019700d75a6333a73e03300d3c79d4d0ab077d00d5dd9d2d49f887100d31f9ad55a1facd00d51aa58e797ffef00d1202e2b57137d700d1d53f2d09cd2e800cd29efe1d4dd1aa00c9a00739931ef0900c1fbd1919d3845c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨537,86031,0xcf90c34d22a3301000000000000000000000000000000000000cd556bbb916ef24000000000000000000000000000000000000c72aa870cb25ff600d72b52cfdf2037300d1e32fe9d23d2e300d5b5fa15633de1c00d15773977b3c6b700d51d53ec2467c7200cf974b18ddbdd8200d33a759cdace06800cd745d36e1379e100cfd3cec56788fb600c926f05214d113d00c7891a41424034400bf109cb02968ebe000000000000000000000000000000000000cf918a0b695f17c000000000000000000000000000000000000cd559a5480095ef000000000000000000000000000000000000c724f9bb3f6961b00d56bd2c31b286e500d1e46f14cecfa1800d50b86f49f480bd00d15845014c63c0d00d35dd0122c8e66e00cf9814648637bb200d183dccac0ed3dc00cd7494cecb6326f00cf22a7188373cce00c924bebe01cfcf400c5ec6830333cd2300bded864bcd7bf34⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨577,88891,0xd3076c42d339e2100cf59730ef9e909d00d175cf39bf0d7c100cdd778f6bb2c81b00cfd15c507bd607200cd064a95f4b468300cde029671ce602500c9aae64c433773e00cb3af69f788434000c3d0ebbf38eab8e00c1fc4e2d9da4c7b00b99b8e6813b0b83⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨459,91833,0xc91e143f75be5ab00c9275c4d0548cfa00c92d74d311f5ad400c55a935ce0c7c7100c596f11fde29b4400c5b9567790fd87256bd57a331992589000bfa6fe53c706b6600c11b74ddc9dc18900d11d4bef7cfe4a100cbc09d9251cfcf600cf83748003fbbe000cb2544dec99eb2500cdc66066a3e124700c9319bffb0c421f00cbac752d2b6c1c200c5cf2a058e99acd00c7dca2953ab97d100c1477f1a0c56e3900bf66d0c10392fb200b7114c7a711b46900c92094292f3b06300c929dc36bec57b200c92ff4bccb7258b00c55f07632a44b2e00c59b652627a6a0100c5bdca7dda7a72f56bd6f6d04063d21400bfaefdbe1241de500c11f7492ef79aca00cffe99a4e17f54200cbc3d8df2bcf43300cf5cf3c047e3e4c00cb276dd7cb224d300cd9b702a3c49ec900c9341be96a40cd600cb883c96f69864100c5d39e0bd81698900c7c0115bf8b064500c14b7ecf31f477800bf4d26ae950a6f800b71bb645b9df40a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,94165,0xc547e87dafaa1fd00c5521082e99d8ec0000000000000000000c19beb8bc6fee3400c1dff95c67ee7770000000000000000000bb0edeb953e185f00bd16f1995edb9d700cd57416d432433a00c90b19d479f848600cbc6b02e9363c4700c75448d81f592b000cb042d1382c593500c55923ae352813c00c7e87b3f5abd70c00c306af7d3d4d31300c52988e1d5c508100bd9000d9201016000bbcb5f1641032cd00b35187be324cf310000000000000000000c55590ecf3ff1a800c55fc7be73c6c350000000000000000000c1b3e3a9799a88700c1f84cdf8f77f100000000000000000056bb4ef814d4a2d8b00bd3089f0731281b00d10e188b6984cc700c914685ceaf69f800cf65c741a619d0f00c7607dba51dc21a00cd997270146cae200c566e4feac154ea00cb805e7aa9f670500c312f63e69038a700c7d43d4a674a73000bdaa5a2a96803ea00bf6976a212c7efa00b380b9fe5aff4b2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1123,95129,0xc17f8ff8c055e74000000000000000000000000000000000000bf071ec688cad91000000000000000000000000000000000000b7bc8ed135aaae600c98c35429e9f0eb00c532feabffe3b0800c904363e4f0397300c3843469e01e31b00c7287f4461d33c200c188c358c65808300c517fef481216a400bf2a0717c42b5b400c15d9f466edf48600b999ba2ab3274e500b90985d0007fa7800af552839864db4e000000000000000000000000000000000000c19eb43b44b4dd6000000000000000000000000000000000000bf247d8f2138b08000000000000000000000000000000000000b929b5b257e932900cd37c3289bb048100c54752d584e180300cb9980dd4e98c6b00c39f65dbb2eb07800c9d29b48bd734d400c1a82492219d3b900c7b8a35b08b776200bf4822c481ca79c00c5131b03fbddd1700b9e3ead0b6cb6f700bba1dc75b6c8e4c00afe7764df3dc77e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1235,95451,0xc96368bdbe6bc6900c18252a4c58bc7100c7d1272ee9d42f300bfea6d36a76fda400c707747191424ef00bdf453e63b0570a00c3e9cae4facaa1c00bb7987a13f41a6f00c12282104ebd7f300b5f0379c6288d0c00b7a8ecf258f921d00abf39438227fabd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨691,111096,0xbbc1ab2a39f7a3600bbd1fbff397660d00bbdcb33884cb2b900b7ddc6d649ca08100b917039ce8709d200b92de091b36b9e256b100db01df54eab00b31767e60943c6400b37592af426340100c5a4d7848c8301600c10570a1cc1c80800c3d9749cf28bd7d00bf1a81fa8fe1c5f00c1ca6734241f32400bbe40029290a42800bf6c488e40097f500b93c62a5316602c00bb70d6f6b63cd5500b3af343d005f75400b31b273131d0eda00a94c00120dd4cc8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨282,109107,0xb7fa1acf335a31700b9055d207908fec0000000000000000000b520ea9e8167cec00b54ed5cdd4523990000000000000000000ad6ab45ffe244b500af663f819f7e71700c1bddcf80ec681100bd128e96cb4111600bffee0e230ecb1700bb2eb18c3d8f11100bdfb844d11e1de100b90b29b485de23100bba53cf75c625bb00b56d71af24492a400b7d611f2806fb9900b1029523ea4dadd00af467d8c911f65f00a56eb8613a4b6e6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨310,107788,0xb5296ff2263b151000000000000000000000000000000000000b1725adf3cbbff5000000000000000000000000000000000000ab191efcef5b83c00bdeb53c4967739d00b92e10cbf20b71c00bd1d54460653e9b00b7522cb0e0dbbf100bb20b41df260f4e00b530b9cab42a62300b7e8f18d54a69ab00b1a2053658aa22900b51490b439206af00ad01728df55099d00ab6f7493537604600a17182af64da735⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨386,107321,0xbb182ee736fbf4000b556955f24792e800b9466beee6d194c00b380747e541315700b749e8887d94bb000b1586d26e63efee00b5124f73c0e472c00adbf5798ca0310600b1222d7dbd5a50100a7b16b8f01f173000a76b9580d90fc2f009d41038bbd491ab⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,108279,0xad5e31917e2030c00ad6a61ab28c2e1700ad7262dc778c08100a96a86c04ce64f900a9a9c888a9f47a500a9cdd387c07726656a13d9f77510530b00a38412998eae14900a5051ed6df87b8e00b742d422f08c23a00b185a3ec286faf000b57367444c71c9c00afae73d4a712d0600b36edd933716a5200ad77d6f65fc5d9c00b124836ea880d0800a9e4b2a6bf2866a00ad1a5e3be6bfb7b00a52e2d303b9187600a3730984b8ffa6c00999c1fab81afff2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,109311,0xa988911d2d363ef00a9955089734fbb70000000000000000000a5ac59ddd8f0e3e00a5f39cb2c816d6700000000000000000009deb98082290c21009ff59250340174200b36b0e4eed6921200adb13468ad06d2100b19e4c86de0512400abdb1ccbe14c67c00af9805d7ae796d600a99e34237939e7900ad4b35e88d81fff00a71193365261a6800a95ff02815ea1b100a16b0d85d4ec83f009fc781fae9cffce0095ebfb107b5bf46⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,109527,0xa5c744515f384b1000000000000000000000000000000000000a30f8fd9d2ff26f0000000000000000000000000000000000009b876e5c09f693b00af984a008122a3d00a9e391ac4544fe500add1dc454ea7b9f00a9099029f7e491c00abcd107470b2d0900a5d2840275d713500a97adcdafcd143600a33409e305387b900a59b5efadfec39b009d6b2cde274727b009d097c67b9a7b190091fda81b42be640⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,109691,0xabd06addf3a144300a710ec1cba048cb00ab0869b2709d87300a52b0e70967cb4e00a90473a31e0ea5600a30480ab2a4c77300a5a499c83396388009f46fc556fb7daa00a1aee5dfba5cc33009931d8127046b0b00990cf6faeb5cbb0008dc7450d01d3096⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,110776,0x9f06bdb4156dad7009f0ff58d734e153009f16036f15b2426009b08f327c90ff43009b373008b481e7e009b518886a3e8c935691d0e8967a0a39100951620ec2444f49009574ce06a49956400a908eafee6f05da00a3337dbf9c8240300a729c748723238d00a14bb0a69b7472700a51eeb20410f465009f1a235b944ba5400a1bdb0ed2002ca3009b624056b34c5f3009da2ffe9fdfb4710095aebf55c3d56ce009515ed9445fc3f5008b2b9356f3d392a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,111711,0x9b25ba0598939b3009b2f51b3248fbb200000000000000000009739ce49dc27cd000976de41c967d16000000000000000000008f6c55fc71f43a000916bf4cd5c62ea200a527352e6842f2f009f532241c01cc8500a3499d34565d931009d6bd2152abb53c00a13d6d2ad1f21b4009b36024208e79bb009df7f10f49e3478009790a3151f34d7a009b063205d4631800093059a7c811383600915948b02600cec00876c24532079f63⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,111751,0x9754c9b7be85a26000000000000000000000000000000000000938fc6d860c5bfd0000000000000000000000000000000000008d242aeb564f32500a149e862976416d009b78b45114be2bd009f70fd11fddf27f0099958dc518cfd60009d65fd34d8680d800975d39e42cd3e5b009b209f7aa70cf020093c522b6e0067bf0097347c635bc5fff008f09cec75ee6329008d96bb4b4d818c600837ca85538b147e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111732,0x9d760d78db1fa570097a86e85f703b34009ba24613faa94030095c8c6ec8a863a6009994da8fb9900f500938736f578a7a30009741c9d835b8b84008fe4c1ae572c8380093465cfdff373df0089ca5756f73832a00899660fd196abb4007f41308ab5ffed5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112379,0x8f91724ee5e0606008f9eb32535a14ca008fa78b5ab33f3fa008b9b799608b8a6f008bdd970d3a565d6008d017baefe7fe50008374141b24aec1a0085c21df41136959008723365805676d90099a64a3299cf2e80093de08c05c97e6c0097d4214ea4e87750091fcab4a508fcfc0095be00c6de4dc0d008fad66c8cd0cfd6009357a73d3548ec2008d0d3a4b4a6b389008f453df6d6c238a00874d2b85c9797b50085904f349780add007bcd3480a6b2ea9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112671,0x8bb6a870c50b491008bc4c4760094014000000000000000000087d3fbe3219438a008910357a91744dc00000000000000000007fa45da4530fd9a0083053159d72aa420095c6e7f87adf238009100c6eec11bd9d0093f70f689d79f6b008f10e7a2ddd74680091e0c1d0c3f25e1008bce76f3f99ef01008f7b1f8af63bb1a00892948cb6e9b890008b88019e3cadc0e00837ad50195b6d29008145bb741b30807007333496d7b8baa1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112407,0x87df557a737d779000000000000000000000000000000000000850f8b116a4a7900000000000000000000000000000000000007bbf3175827b2c70091df4f36a58e893008d0e7c3214b3e30009109d6e00de9635008b20b2ea72a45d9008dfeeb93554e57f0087eb80b2032284c008b95ccebeea0f9c008536a1cf0a8ed220087a02f44816321a007f383f6fbb4d2820077ef35cfdd80d10006b481bb1bd5c811⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112523,0x8df975c29f0259900891d1a6c4570b57008d175ba3a5a7f1a00872ea9f0d29a674008b0943b3a2638d20083f8800998b40f0008795bb29574fdf300812135eb8d52b3000836de11724ce0d00079055b1172c0b26006f4f2a140a8656a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114197,0x7faa2b0e51f49de007fc17e78d5816b4007fceb381d5144c4007b3f08e11c0fc4d007ba1929bda30b8f007bd215b55879c0d006f42f12ab60d41700738ae8dd3247f7300750e4f74b396657008b03e6b1c770f320085235b08efd4ded0089192ce87f2104500832cdd638657bfb0085fe85a6cd617db007fd7b346a2a6c63008364218470a0ac0007bf0bb7f48dd256007deae698309bca400753961d25199e3a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116707,0x7b840884ff20cc6007b98028d7ad66460000000000000000000771700b6461f82c007773da5ad41670e000000000000000000069e681de5561d4d006f9737ed85e82a60085f60fa5fca7602008116caf748b92450085091a5492490f6007f18292322a08b50081d2c6897fbe530007ba5406e1ed4738007f3eb5a3257a2ea0077ad0d7bbf95e580079e097c43f80bf6007143265c603a3e30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118552,0x7763af939503de80000000000000000000000000000000000007319a59179ad65000000000000000000000000000000000000065f5abcf02724820081cdf3b6a3fee47007bfd8e03a5484bd007fe028a4e7af4d70079f77d6491e2015007d9f963a469f566007772863b26e111c007b196e1c27468ca00736ba4c1f9e13be0075be5424988f808006be6d201236b9d30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119833,0x7d9c0fac794282e0077c463632fe5e7d007ba738d66c775aa0075b8ff1edac6b8a007967ec22088846700733c044b5d5ce920075d7fc28b173bfb006f130917a20760800715c0d149606b3d00632bde3f9887dee0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22151985744693583041341957763572357299968955122634306334940932

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

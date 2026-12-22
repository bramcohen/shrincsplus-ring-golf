import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,30⟩
def factors := Factors.ofNum 4932 8418 5500

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨282,65538,0xd5caed5b27acb3a000000000000000000000000000000000000d72a9c2d0a0010c000000000000000000000000000000000000d75a8120482aff900d90af3f5142d0cd00d503747c53633c600d9645077c17718400d55a719cf5377f400d9daf9ecfbf437800d5cb6f1104e2d6c00db3b88dbf1754ff00d72c3f049f9de4e00db9a8c7f594fb4300d766a12174448fc00dbaf4d59de1a8bf00d1726fcf28ce35d000000000000000000000000000000000000d7d1ef55f677807000000000000000000000000000000000000d92eff570df7122000000000000000000000000000000000000d95ed1fd33d20d000d72b481e851f81b00d707923bd719e8100d78f6e33158b89300d75fda92aba2d0100d90a1c0f48ea91000d7d2749fe817f1f00d961148f22782f500d930adbcb62590f00d9c84c7c0e8fe1300d96b47a0683311a00d9bf708ab1d7ae700d3438f991fbd467⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨461,65538,0xd948c4b48c0eafb00d90f8454524c59d00d9650e2bc463f9600d924712dba4003000d9742c8219f248900d927d942e4f856f00d9669f1379eec2900d908a208e5ee7e400d9126865dc790c100d714341273e437d00d3b2c1a7f4598a700cf988e0997058a0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨445,69333,0xd7770aa6efbb55600d77c46ac747a53000d77fb6c2f08cd0000d5b8f0f3d57c56900d5de5ca9ad05b7d00d5f3af0d112668a00cfb6b36b189c45c00d30b3511e54d9af00d360b5411a8a27a00dd2f04c234e63f100d908d7c55fcc97100dd166a7e52b7be000d7dee57809fe43b00dbda0c42b478e1500d7820e5c037429600db638964a2b931b00d7009b5fceb0ad400d98c3be401406fb00d39509015d9737900d397f08f65b31ef00c9c671310f6f0a700d77733b288fc82200d77c6fb80dbb7fc00d77fdfce89cdfcd00d5b92e2d6c168b400d5de99e3439fec600d5f3ec46a7c09d400cfb7c40f7c0347500d30b793afe275b500d360f96a3363e7f00db5b46ef049495f00d908f1ca355673800db4014a3c64dbc500d7df157fe0f5b0c00db115034702089f00d78237679cb556100d99bbec80ad4e7300d700b9fc99fdc7800d7cbfff79d54d7a00d3954d2a7670f7f00d1b7a78bbfd32b100c9c890e208fd6bc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨631,76776,0xd5650f47fec700900d56a6500a0e74ed0000000000000000000d36c3b2efd9674d00d38a633ca9235070000000000000000000cd43595e230f17600cf577ffc8235b7500db80061679da37a00d743adfafc3ca6a00db3ccf263e2c7ed00d70550b338a079500d9dc81378c826d200d56e12ae1a9411b00d9372e16245e07d00d39e35a5bc3f28a00d723af401acaf0e00cfea56e20a7edc000cf353e85bc932bf00c70d3bb2d556d870000000000000000000d5653f16fa145b400d56a95491a992930000000000000000000d36c34505eacf7100d38a5ed251ca01e0000000000000000000cd40840f9fc557700cf562a53dee49fc00d9bb2fec2b3fffe00d743ebb5bd1a80d00d96f15d4e28554000d7057e9785fa1b600d914ebd6ccc96e100d56e43495a1ff8a00d76b63fd74954e300d39e32ca13eacf800d555ddb45b24b6b00cfe90e12b6daa9e00cd5e3b7c1312e1600c5d93a8a3996d3a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨549,82032,0xd31f0a4bb4d1437000000000000000000000000000000000000d10bdf0809ea8c2000000000000000000000000000000000000cb0d9a173c9b47700d973bfeb9fbaa3200d531a8f5272221300d91df24a61652b700d3ca37f8cff406800d78b43d5ba4ee5500d322e99cb32800f00d5d178065a2fddb00d11ff6205bafbae00d376cd4d668f5be00cbf93a76c1b170b00cb71774eb01b22000c3064a730bde266000000000000000000000000000000000000d31edcda816ba19000000000000000000000000000000000000d10b0492a754f20000000000000000000000000000000000000cb055ac7d1e2c0700d7aefe5292f9c2e00d531d98c2d51c7a00d74d0f03de41cb700d3ca54befcc202b00d5cdfff98d9ba2d00d322bca40ac50a000d5119760b47527a00d11f1c5fc69a3c500d1bb39bb7d89b8800cbf0ce7a5d3a6bb00c9a616a4f9ea1fe00c1d0c6c4f62c139⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨535,86171,0xd55f7892d89dea200d1e7221897e770800d501ac1c913a87500d1582b48855d92a00d34dbdf58bf061000cf90dec3b3807fe00d1687c3a60f8a8300cd59e49e86ca66300cdf59c29111e97700c7a02fe79c7eb0d00c5cb483671c3f9900bd96f527cf67925⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,89911,0xcbcd8fc6f9b1aa400cbdbbf313caf7fd00cbe51033af3e3f300c926163b402be7500c956ff8e7634d8700c972de09638ca5460c1430f452ac01c800c3812b0474ed7d800c501003802510be00d3ad0dbce30fa7700cf543f4662822b400d32a025890a932600cdc7e3c57f1352b00d1678a3919bfe7e00cbeb6917ca71f9b00cf5f142622328e600c9848d526c9084500cb9cb08fbea32a400c5286cabac7700400c35b5e20226e8f500bb1520f6459018900cbd199454eb1eca00cbdfc8af91afc2400cbe919b2043e81900c929d1388d4765500c95aba8bc35056800c9769906b0a823560c15873dc5c3959100c38867e4d8288d700c5049ea833ee93f00d374200a156bf4500cf56bba9344346800d30411a15041f4d00cdcb4917c3a138300d13b69e7302cd6300cbef72961f723c200cf37371c2bcfa0700c988484fb9ac02700cb76c65c105ae4400c52c0b1bde1488400c33806ba2a56e0c00bb1f6cf3fb21ed8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,92710,0xc91342d1452fbc400c91b4db525f683e0000000000000000000c56a9e1c4f531e100c5a2d28237c12430000000000000000000bf040f3709ccf5700c1034d9e912825400d110a1ab8a1fcd600cbab087f7bc315300cf6f57d478213e800cb1528d0b4329f700cdade107d4d763f00c920e6d2f16625200cb9f4604fcebea400c5c847c24895b4700c9087ad13479b1400c170497aa8c10f600bfc74fadf4fea7b00b75d1649eceae260000000000000000000c9182d43faf4df100c920441afd409010000000000000000000c5732ada3eb10eb00c5ababd003e86da0000000000000000000bf150b478fd4eb600c10c8151d3b20b400cfd9f112c425fea00cbb18beac78442400cf414e61de54e3000cb19892e095f16700cd79b7d9945c60900c925e55cf308f8800cb6fd77f3a940dc00c5d151a5736e11600c7dadef7685220100c17a2bd23ff90bd00bf9a1c45527b05900b763c288710fdbd⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨581,93928,0xc54d370fd8c473a000000000000000000000000000000000000c1dbb5033019553000000000000000000000000000000000000bbb2c5eab53f5e400cd48be1e9309d1a00c900121bdd37fa500cbb5f4cbf37014e00c748edcac46c45c00c9fc95be7ea653a00c554bf233a0cf6100c7ec318ea13cc1400c30b40dba1cbd7c00c53e9f7085e871e00bd83c12c14b2f6600bd0ef8a68e2869f00b3749e6760f342c000000000000000000000000000000000000c55e9f9d17203fd000000000000000000000000000000000000c1fb6a1aca2b4a1000000000000000000000000000000000000bbf66225b50f7fe00cff62eec947d2fd00c90ba36e37fdd8500cf4e822166c7b3b00c758416f4fddbed00cd84743fa7abf9f00c56640435176c8200cb77ef39f896ef800c31b6e8fe495fb100c7e6b96ed38e64800bda7f6156e9dfb900bf9deeb5ed889c500b3ac28147f17c11⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1291,94412,0xcd2942054366b1100c5467c6f4d4553300cb89d91cd83829900c3a2b45c39978dc00c9c5a3219c30d7200c1b15e5c21f87f200c7af134d2fecf1500bf4cdca50720e6300c50893b8c6f433700b9b692e22f99e6200bbb77ff6d2f1d9b00afea207d1c2ecac⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨717,108683,0xbf798470669e20800bf86e73d955b94800bf8fb1dda2ea25900bb9cef05fdbee4b00bbe12d427e6101c00bd0407c7f1b424560b3eca429a69c2c600b5f82e6cacdb74700b74dd3c77fc957200c946278a220051100c3a0e3fa012386500c7774aeeb0f642300c1cd139b75003bc00c57477dddf29c0f00bf95af339f24d8c00c32fb64d1ea0bdb00bd105e1a49a540500bf3bec8a30165d600b77fd9c9d8fd73900b7111701a3993ff00ad5ebfe89a9055f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨276,107095,0xbbb0705712c0e3500bbbe4685a3b39540000000000000000000b7fcbfd07aa509a00b925b056d48d50d0000000000000000000b164975c9137d9f00b34c512d0afc63500c5631cc21a1c1d300bfc0f9b7c8037f300c39ec2cf6646acf00bdf8dce03aae3f100c1a4ccf9e218fc300bbc7ed2d3e0e0cf00bf6546d8e2df50100b93fe2ff1b110d200bb9a722f96be49200b3d80f57bbcc17a00b349ffd2c552e4f00a988a6b097a8805⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,105965,0xb902aa9462de1fc000000000000000000000000000000000000b54c7d4e8b49408000000000000000000000000000000000000af181f13727bc1800c18f976257ca27600bbf81fdf7d60ff200bfd86b7ec1bbfa700bb1f6ed560546ca00bde7a75ae6a3e7100b908d2332748e0700bba68bcc10b59aa00b575a7ea662850300b7edced198fcf6200afe782b2bf71cac00af768db29fe7dba00a597c9f869a58a8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨414,105536,0xbdd0ffdc669df4200b9239443ec0889100bd13b4dd96c855900b74d572982a32f800bb1c772066ef3c700b531c501765c2b300b7e54084f10034900b19afcba09b635900b50b3774b98573d00abb5d162c000d3900ab7b973ace10d0400a16f49d50a5b4f2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,106419,0xb13ff237641253100b14ac4218afaac200b151df54ed5dcc200ad5b6a36b225f1300ad9587f272161a100adb6a5139a122f460a55852b5a94d2b000a790ff90a2c0c6100a90c439367bd92e00bb120fd4a928c7f00b553209e7be354b00b9413b82723dad100b37e28fad6a243b00b744a4bb4f48a2700b156b6bdb30eb5200b50ad743bd0895600adcba85be668f6500b1101cb1d0fc6ce00a935bc91d6f3d7200a7991781c92ca70009de79befdaa2896⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,107293,0xad71c9525d991de00ad7d50169e9f4b60000000000000000000a9a8d5b2eef858900a9eb747c055e54e0000000000000000000a310f64a96c6e5000a5095eb6ad3e95900b73c172d2c6e10800b182ecbfe6e012400b5700f6160391d600afb1a2a552ef0f600b373a9634df237f00ad8558d08dbc1d900b137995bb9965fe00ab0bee0b35c225600ad5bfb536100c2300a57b9f92336a19500a5033636022a5e2009b2958487e4194a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨288,107387,0xa9ba19365e4fe00000000000000000000000000000000000000a7149027451b6f70000000000000000000000000000000000009fba43e7cac419500b36de54b95a206c00adbcccfcbfc1caa00b1aa76d7a67966f00abf3c654709b03b00afb12ac4e9cb50d00a9c480d307585c100ad6f89d058f997e00a73748d066b842f00a9a16ea0161bd5d00a188486c96b778400a136a56e9e84f20009743a0a31b72f6f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨377,107505,0xafad3c0afce112000ab02fdde9fa71d500adf36dabbb14fcb00a92262aaa20aed700abf8ece069b879d00a704c4c091d779b00a9a4fb3d4cacb1e00a355d8bd24b366f00a5c3d6e548892a1009d6028399910aa6009d41381efefd02500932d08f880da82c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,108567,0xa310f8631e596f000a31a32a53e4096f00a320421bf24c024009f222b4b9ee7f12009f528223f87ba2a009f6e0d288ee9c666097248de37042ddc00994aa941b6aaae30099b7ac842d8a06e00abfa7c8099f085900a72da353142bf1900ab22ec63facb92b00a54d0dec24cec8000a91ff3f9571b82500a324631c6969a9f00a5cf20bfc0fd85e009f7f877b47d45b000a1cda7dcf88f6690099fa63fdd11e75d009965144602146aa008fa079978e12455⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨235,109426,0x9f3c4d5cc9c958a009f4622842ded47400000000000000000009b6589a93ac561b009b9d0bf0ad7f110000000000000000000093d931708d4890f0095bed9081741a9a00a923c20558c578500a358228cf0cf02100a74d26ca0c3edb100a17a2de5185f79a00a549e0683de3b9b009f4cfcff7d076ea00a30f4a303a29923009bc20acb50e2f0b009f29f93c45114ac00973c16a4803f58f0095ce338c5b38b2a008d0419bfd5667ce⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨252,109394,0x9b7c262e027fba000000000000000000000000000000000000097d630f6dddab0f000000000000000000000000000000000000918426ca453500c00a55195faaac76a5009f8bfcf669173f300a3826357dd1339c009db4fa08025c7c100a181a490bf7d484009b8509d3afe81b5009f420d1351cf5b10099081dd08d9318d009b69fe007a2ce5700934efca038670f2009318e7ed8f281650089208f5e79d8784⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109335,0xa18ca11cc001fcc009bce89c1c72ce80009fc6045264f73650099fe62de5abd45e009dc432e671574af0097c420e49aa92b0009b7485871bedcdc009526411a59e6b0800978e9f47b321d82008f3723a4afffbeb008f27d22707baa630083fecddfc0051c6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109928,0x93d147fe13165b90093e0991be36f33e0093ead1dd6c8d1dd008feb56c8fa721b800911dcd65a7f567a0091347d81123551a008759a202ee5d73f008b09ac92f2cc482008b637d4d85d5a8a009dc50d9a6f3b0950099072673a19a354009d00a5be85a83c800971e9272382ae520099f5b7de165e88f0093f196c341756e100978ed3dbca23abf009142bf9dfa7973c0093892a156b69ebe008b9c7455dc6a61b00896ffc29afb34f6007bce7ade2524e7d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110534,0x8ff5bf95936853b0091030ace6f973c000000000000000000008d0dd8ca8c49c88008d3bee34db39aa0000000000000000000083208979666be6d008710ae88c8189aa0099e76e48e4edb3b00951a1b6b15faea4009912bfeb561ad42009331e6339a3b76300970c0913487bee5009108a7d6295e4380093afa046594fa9c008d5a2d1d9ca2702008fc2877c2228e5c0087a92ce1393c4f4008160d2b261be09a0073eadb24866a198⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110693,0x8d1175830f38e560000000000000000000000000000000000008932981b183c5020000000000000000000000000000000000007f1f8134044be310097041319751a2cb00912cd7565d59b3a009524bdac5929223008f45bdcf8e7005500931cfa9e6607409008d18754c5238703008fc7a88720d305b008961239f12a016b008bcb72bf0aa69f200833e030d1d75bb40077ea0127bfdbfd400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111352,0x93129322118cff4008d3cd12b140281900913242c73071be8008b52fb20acbd199008f2420d22d3e2f400891a91c5d4de183008bbbbeea7509a9900853b5752f1fdd6700877d2ed0662cc3f007b4e21fef16d1400000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113599,0x83ca5a95bab9a640083e47bbd2c166d70083f34728e16d522007f38cc1f2eda73a007fa43d05be5852d007fd92233621c65f00719cde51a8b60ce0075f8e0466175ce400775994b8ab54f4d008f16b4ef3f30f1300893edb3885796e5008d2e60e248dda1b0087496f5c03d26f8008b10fbeaa0ee5990083fd5bd4d312a3e008772cc0cc686fea007ffa8cdd63d30980081bc378b862b3b9007790a57c88a83060000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116786,0x7f89a92bf663953007f9f8aaf01cc8a1000000000000000000079e35c64841d25a007b53fce35f3dcbd00000000000000000006d36fd712919d1a0073044e644120b3e008b05ad74cf2da43008527d028884cba000891329f18317c07008326e25352030620085dc3d74d285c8a007fae09558f4c04d008336a66bd15cbbc007b9080de82f3622007d8fdcefc9c4b9000739d22534bb69420000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119425,0x7b4f942cdbb35ee00000000000000000000000000000000000075bbc1fb2e0d70a0000000000000000000000000000000000006940aee4eae7a870085cc50e8f85c354008101a522418e5b80083d8b4a13abccc1007df46b5ea5f80b900818d6a346149f9d007b5f4625a03b484007dfa3ed19616c61007731db6ec757f01007959bb02478752f006f3730aad6474b60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121469,0x81821b5d239ffbc007bacfa89f90200e007f85232f5695091007997cde005a8b99007d3e991b6d2a7b00077135f9915bcd13007985ef64ccc5fb300719b338424558c0007500c393b90df7a00657f5e8fb3caedd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 689546998643094202563116398780658934718057102334729381939669709

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

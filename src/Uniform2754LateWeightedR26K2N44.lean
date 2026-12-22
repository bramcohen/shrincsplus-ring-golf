import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,26⟩
def factors := Factors.ofNum 5022 8796 5623

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨337,65538,0xd5c7ea72cf4e3db000000000000000000000000000000000000d728858c1a512b4000000000000000000000000000000000000d7576248b9edee800d9093a93ca5022f00d501c9a0cd1a3d100d962029c236e19300d55836a1efa2b3f00d9d7de1480ac5fb00d5c86c28ac8460d00db3961ee22ecd2a00d72a2863afeeff600db97591ee7c688c00d7638249e6077ea00dba9abfd0e716d200d1461bea6699cb2000000000000000000000000000000000000d7e4440c7a99ce7000000000000000000000000000000000000d93ac9f00b6c503000000000000000000000000000000000000d96bcb28f4a04a400d736b3605add46900d711fa35560a7d400d79eaadd6b362f700d76dbd752a521ed00d9143cfbc66819c00d7e4cf52a07f4f700d96e6a053f60c9f00d93c8ba9463227500d9d90a0928c276800d978d00636da3cd00d9ccefb208e137e00d32894ea36f89d3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨539,65538,0xd953691ee0c144000d91873112b6d1a400d970562efd6a88000d92dcb00e2659c900d97f605728845ea00d930bedf2cca3af00d97043198f1927e00d90f62e22a4745500d91711c993dde8d00d714f95cf3620e000d388d306ff354f700cf5eeeac3349f8c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨448,69465,0xd77bea1b47d512d00d7814e6d0b08ac800d784d8faf114fc400d5b86ffa0f9607700d5ded02835c2cdb00d5f4add74918ddb00cf8b65ae01587c600d300d228e8a175b00d3568f6ac2c1fab00dd35d029ebb567300d90e9d0029f495100dd1bf1541e92f3c00d7e7ebf1f02b4b000dbe177c039e0cce00d787429c0f4a4e600db66707bd26002400d70146f7185cf2500d988c140de563e800d38b088b8e14a8600d3618a4a15211af00c98a34bc75f9cde00d77c4f8904e4dfd00d781b3dac81879900d7853e68ae24c9500d5b90667c07757400d5df6695e6a41d800d5f54444f9fa2d800cf8df81c40c9a4b00d30176c4787dbfb00d3573406529e44c00db730e6df317e2d00d90edd6af14ee7900db55290682f0d7400d7e862db8f58d2600db22244e4d9b39200d787a809cc5a1b600d9b1f5622c88e0b00d701922df0cd9a200d7dcee1451efe6e00d38bad271df0f2700d18f0126e4a846e00c98ecd898fc4820⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,77028,0xd5628d1e249e7df00d567f8f2fedbb910000000000000000000d363c7661ae207900d3823bd277c83860000000000000000000cd1fe4453e97cad00cf42d9892403da300db82aaf4bec3fb600d745864a0f6b19100db3db55d3179a1200d7059d7a588184500d9db0084366360700d56bb607200db2f00d93359143fbd61500d396432c862c01300d71b495d339d36b00cfd4001c689f1eb00cf0d4b5a96b2bdf00c5cca0c79b8e0fb0000000000000000000d5633ee8e6faab600d568abe9fb8f0570000000000000000000d36474586d8768d00d382eecc75ff5800000000000000000000cd1fe33856ba2bc00cf430bb6639cf5700d9d2623380b040400d7462685b7d1cac00d980c793ec047b600d7061f080a3744800d9208fcdfa3e10800d56c69caa7d38ed00d7773f6ad75822900d396f9fa132be0f00d55b43cb2052a4c00cfd4515157a28a900cd3f27954a07e7600c59b19016aea06f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨547,82348,0xd3178b24f5fff9f000000000000000000000000000000000000d100a4827acfcb1000000000000000000000000000000000000c9da57f0ea65b5a00d96fb75cc4d61f200d52de4517b6673a00d91985f547679e600d3c235e63bf844900d7828f1afb9037400d31b69cb325ac7f00d5c2c69b493edf500d1149ffae54ce3300d364728d4ca738500cbd228f2367566200cb3c72d904b535900c1b4c4247167472000000000000000000000000000000000000d3181fc7487b818000000000000000000000000000000000000d100cddbfc75579000000000000000000000000000000000000c9d187761b6d67500d7bd95f71ca180f00d52eb27c6bc181000d756c1e9e93418200d3c3557f418651b00d5d852d7cac8aff00d31c000fb0a237f00d51504eb21a235b00d114cfe4bb0cee000d1b8e6145cc22c100cbcdf9d0283067700c982a04da4ce4a300c189ee7c5d6cb45⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨574,86521,0xd564be7e803224300d1d9d3440e7f34100d5043a2ce74ccae00d14cfa2e374b09600d34e8c92ea1300300cf805c31dd42ef600d165349091e81a500cd462c884be928500cde52d88b01db7b00c76ece097d8d47300c58e785da0cff0500bd46fe76c103b1b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨457,90324,0xcbb043ba9e1e59700cbbddd9519855e700cbc6cc5d3a87af200c90ba1be545fbf500c939c13cd7d6f6d00c95408fc9d2722e56c10c577655d8aef00c34c846bb59f90600c3be10761466baf00d39a60f051505fc00cf44d6b0cab1a8400d31b765dd832a3c00cdb079d5ac5ea0d00d15310d19d7c17700cbcce2555104d3b00cf465ff773cf6d600c964b62cd3e79ab00cb728cbee19003700c501c72c06f0a0b00c319a060c8d32ef00b9af989f74cb00900cbb4072110bf57200cbc1a0fb8c265c200cbca8fc3ad28acd00c90f0f0a13e012e00c93d2e8897574a900c95776485ca776a56c11f23151f83f4600c352d43c3b6d29e00c3c460469a3454800d36eccea554448500cf472df9176cb6c00d1fdecea74cf27e00cdb3a9adebb84ba00d132a03d77b00dd00cbd0a5bbc3a5d1700cf2a5f557faa6ec00c96823789367ee700cb5bcc12506540500c504ef1449d76d800c3051935d40532000b9c02a33442b2d5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨521,93228,0xc7f6ba81b0d50dd00c902f4e578d0bcb0000000000000000000c54073256542f6b00c574ac6966bb16b0000000000000000000bda47c8591a8cd700bfb5d19bdfd15d200cffee88e74e93ac00cb8f360e3d6e3b500cf55dec39f4e22d00cb0112af1b1c15f00cd8be3cdec930cb00c9083e3e4a0d85d00cb782f3d3f5758900c59780cbd39df5f00c7d058da9b56d5500c13a4e8efd592a200bf65f13004d258300b707dbb65247cfd0000000000000000000c7ffb95ad77616400c9077f75b3ebe4a0000000000000000000c5482971d876ea700c57ca90b28a32550000000000000000000bdc479b74acbd3600bfc5f57429b927e00cfc9add9ace42f600cb953e652c5bf4600cf343b35c59627e00cb051be8711b56b00cd66a091b35a11a00c90cd065557a91900cb57ae62e44590e00c59faa0f1b45c7500c7ae8a506aa842b00c142f8c75c88a7000bf4c893738153aa00b7102f3fc265093⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨598,94549,0xc5289e73b15ea27000000000000000000000000000000000000c19ad5ef843793e000000000000000000000000000000000000bb5a0eb257e852800cd2ceaf49b8616000c7d383f462bfbc600cb8dc113d152a0c00c72993355ebe33100c9c88af34ba0bcd00c52f985d77bc8a400c7b26573cf27b0a00c1d0a1c764a32c900c5115151bc37f4800bd413aab483900300bb9f363ebec933a00b313eb33ea47e67000000000000000000000000000000000000c537c6fa4496fb0000000000000000000000000000000000000c1b60d4a2dd0688000000000000000000000000000000000000bb93c05f92c23b900cfd99041b240a3f00c7e7f2bf2dd7c0000cf38fa9d080574800c7370b4b35cc81100cd673cd5d0d24a700c53ed774d192a7300cb55cfb45050cb300c1ec701159b2e5100c7ae20d981148ed00bd5faa7455bcf5f00bf46b73eff3f71800b34166db971aa78⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1352,95088,0xcd1157ddd53019e00c521d0fa3e7cbd200cb6726a7e418fb500c37030d71742f2500c998ae90fc3a01b00c177218eabfa44000c77da271c2664fb00bf188725a28ecf100c3c68ad69a8576700b95a74fa144834300bb51eab5225ca5100af5ec854bc70c5d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨759,110789,0xbf4bd642ba8316c00bf5811ed506a69f00bf601ab744d023e00bb5a533745de22000bb95f4f698d0c9300bbb7ef2d876b34456b372e81b286288700b58af2f85b0e20800b70738bfd5e822500c933a87427dbeae00c3833c15606a40800c75acf77fda129d00c1a2e72c9cfb62500c54f7bbda00b64300bf6593fe0d04e4100c308e0bcb3826fc00bbcd7ec0bf08ede00bf05dd1e1c1d2eb00b72f759f88d87d600b5922407f14ae5c00abdf97789c21f96⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,108930,0xbb6f7b38e19675000bb7bd262e665b1e0000000000000000000b79c98dbca7143e00b7e0241c7406f1d0000000000000000000b10419ef7a34c6000b1fbf577cb1ca2800c54265cad306e3f00bf916644851522100c371a7d33d82dd600bdba644d4ef68fd00c16e536c51ca07f00bb846f269e6206500bf2df31fa44ba5500b90697fe7592a0700bb4bd70c3f4aebf00b36d62d782d797300b1cf9eab939a95400a9059889bb59ecf⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,107668,0xb7aa36c2611eb83000000000000000000000000000000000000b506c12f0f6746c000000000000000000000000000000000000ad91d79aca52ae500c15e156aefe137c00bbb30d3f84dcd2200bf96c28e70021ea00b9e6d7d90827b8f00bd9ac22f93fd9ff00b7b4e7dbe1552de00bb5a5529d3ca1f500b5297f0a85fd7c700b7852f9b8de529b00af6d434453a72eb00af0330cccf3b4d700a5080b7b7a287d0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨390,107135,0xbd89d4b0d7d25f400b7e6c497d2ebb5400bbcb7029331a67600b7115b7ea44619900b9d0574087afbce00b3e926a4b6c690700b781cd0ea14b8a200b13cd44f3af8f8700b3983d0e594c85600ab357c40a1a550100ab00c6d138cc527009fcc9227588c210⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,107956,0xafeecefe91a97c600b1000f10a7c629f00b105be2fc8baecd00ad012c715e6225800ad2df9a96f39ab900ad4780aa975530e56a3c6734b8a552c900a71572b623aa2e800a7754060c8749a400b9c13543c4b6af600b51226d4d59336e00b90323b2c50f7cb00b32fa7af227c02d00b7008f3e4e1bfa000b1099d8d1f08fed00b39a3245fe2375c00ad57b38bc06020200af8e28a7503737200a7afe24a45611a200a707b374d4d810a009d2a0864abc9920⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,108833,0xad15065665e807900ad1e0c2e35a05020000000000000000000a930328988d923600a962b381e7efdb80000000000000000000a160217a82c457f00a36717712acf53300b5f60bf7c5b1ef000b12f142396f61ac00b51fb99b0684f3b00af4ddb0ca44678500b31c9e4d63e2a3500ad2456f74c0527f00afd06aa0af6d72700a9846419524cbd600abf0bec726c882d00a503be2cf3f337e00a344e5a8c57059c0099642f041721e02⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨296,108933,0xa9414809a64fce3000000000000000000000000000000000000a581f227a335e500000000000000000000000000000000000009f18865cc0115b400b3197171f56f38400ad516d87320395200b142e7b12451b9000ab74ac7ff3a81c300af4164e294f57a200a9493aea9d6ca3300ad09b8f5df1f15700a5b5ae3986dac3400a9228cd24607e2c00a1041c05d1dadcf009f7a82cc57eed14009570f027279d63f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109032,0xaf3fbbccfbf4db500a97c79a435cde6500ad6e4bad704b4f600a7a377c07888abc00ab6b0eef41ab2c200a56fb455dc36ed500a9271221d8d5d9700a1d0bc4b720991300a5306aa87900a2f009bb5ca63f356d67009b75996c51e561700912d8d783e859cb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109791,0xa1769ff147357ce00a18314e2a64e96b00a18b650686d1dff009d85097b40c9989009dc46be792fbb4f009de8410972667a300955c004711fe2260097aa3ce4567e06e0099144e7bf91d43200ab683f1d3f1b43e00a5ab76803f64ee400a998951d099cdba00a3d13aad7c6fb6300a78dcdf79d12f5900a190e658b7aac8200a53869887ba1ce0009dfec5e791dc70700a12aade4137f79800993c620fed58f5100976819f1e3115c4008dae3f8dfdac239⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110204,0x9da39dd0d18e4c0009db0d1552e5caae000000000000000000099cf6877947cf38009b0c228ef27f4250000000000000000000930ca53c31fdc1c00951ae5a9cde56d800a78a94cda9bdc0c00a1d37592278658100a5bec014da5bdcc009ffca20429e179b00a3b53d968b5780b009db9e46a4ab3f6d00a16136cc8c19a51009b240b5a91b4679009d7875260b468ae00958aed52d2e7b720093d39f86bb7431c008b0d1851796c91e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109695,0x99da5a7430d7271000000000000000000000000000000000000971b6eb9f00f3190000000000000000000000000000000000008f636354c4f217000a3aa1484498d1ac009df8f97e57eeb8000a1e4dbc4cdec9ee009d14960cdb9d2ff009fdf320fcfe1cbb0099e5e000f47d20f009d8984efc519e600097411bec4b5bc7d0099ab8b1ae64c8e9009176b07dfcb4ac5008f69bd2b6942f1d0081599f2e4f3f9de⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109423,0x9fc603c9f9b2a0c009b0d009106cb641009f0285b11a4bbb7009926ab49cf24ab8009bfcaee27cbcfa30095ffb0c3896f76e009998420b3cb494700933b12c61ef158d00959400182ed3a67008bafa111d10cc71008705d08249b22a8007960e6db9337601⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110500,0x91c6422bc23bc120091ddeab1aa4d85e0091eb4feac187cd0008d83b5c9d888589008def0f55484efd7008f11f481a4c8891008310f918f44e801008747ac3229993c20087bffe5ff269b07009bdd1bad2426b9c009719800d5712b45009b0b7a00a32704600952e1b3b86cbf120097fc4c557ba54e80091f470851f41e1900957b9518fb27390008f22a634d2de4bf0091354599650a57d00890390367396f34007d58d93a18fc51500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112278,0x8db89f15144b80d008dcd751c1482e6c00000000000000000008977dd0cb60f2e20089e05fac99ac74f00000000000000000007d9b3acf80001f5008351e2c320fc1ac0097de047f2c780af0093181edf88bb8a7009707628ab7b7ab5009126ead047d06710093ea7466eb1babf008ddb47896a7e0d600916b8c0a491575f008b106797153451b008d42dce7cea546e00850bc876cdd8dc80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113421,0x89b0b500ba06b5700000000000000000000000000000000000085950315d6cb75d00000000000000000000000000000000000079a80c1881bfa9c0093cf2b386652ddf008f0e3cffc8d420a0091f971663960aea008d19b283c770179008fd251d3330b34a0089c0d27e24440c8008d58e934ba0d9b30085f4926a824290100893a89d54f4374e007f93ef48d15e9dc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114249,0x8fb7d82a16f519e0089ffa5c1a408516008ddbd33a45aa060008907f19f02087cb008bb0629c59e759100859a79dc3e5c306008934c4c1928371e00819879b37b679090083f995b26e2197e0075faf051fd680220000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3048644913220136786364632450775265132176180813122835899697984976

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,30⟩
def factors := Factors.ofNum 5280 9807 5956

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨523,65538,0xd5c1e78911ed876000000000000000000000000000000000000d72461bb8feb040000000000000000000000000000000000000d7514e0b878599100d905c541a17044f00d3fce44c377f97200d95d64de734fca000d553bfb398df29100d9d1a80420cb6da00d5c2693eef23aa900db351ce657f5a8100d72604932588d8100db911be4c16475e00d75d6e0cb39f29300db9f160a015427800cfe57a01f5039ee000000000000000000000000000000000000d90b14b89c58382000000000000000000000000000000000000d95af7f7fd22a0e000000000000000000000000000000000000d98f9a4756c78f800d755e51fdf8f66100d72e45d4e55a68300d7c84cd02fe0a6800d79381bbd3d74b700d92feecdaef6b4500d90b625cb42d6bc00d992f406256384800d95ced6203076a600db03a177f35215800d99e1e37be0ac9c00d9f4174a667e0fd00d1e8e0752f42817⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨778,65538,0xd97158bb73cd67000d93186074fad7dc00d990446d9da926a00d9483a1ff0235a100d99f7adecc4815400d94a48c3fa6088b00d98cbf39541576c00d923a61e7ffbf8600d92718aff49ba3700d71ca43d3c8d51d00d33a581f43c85ca00cdf42ad9d7e60f3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69717,0xd78e8b0f4840af600d794630de1aa37300d7983994a4f1dac00d5c161200feb94c00d5ea9ed018889eb00d7010f38395d41100cf407b50e79f07a00d1e4ee2ee1b2b3900d34a93f8938e8ef00dd4ad6844b530f500d920a592626fef800dd2dc301b5000e300d902ca892d4fc7200dbfba6b8a50ce1900d79ad6f824aaa4c00db748f9db584d4600d70883deb9932f900d98adb6b226de6d00d38080f80cfc92300d3028012fc7d81e00c9264c4c075c23b00d78f6fdbdb68e3c00d79547da74d26b800d7991e61381a0f200d5c2b198b0f50fe00d5ebef48b99219c00d701b77489e1fea00cf460e51cc3c88200d1e7b7af540173e00d34bf8b8ccb5ef100dbb9e407d07678f00d9213686c3b5d2500db9465ad58d6d5f00d90350bf95cdbf400db5546afa49e83900d79bbbc4b7d2d9100d9f75fa2c66535e00d7092c1b0a17ed200d90bd88047eddac00d381e5b84623f2500d1471802e766d2b00c92de314aab3c4a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨585,77514,0xd565ad40fb520eb00d56b664a5f863700000000000000000000d35b4a5c35d3ed600d37b0f3262d0ace0000000000000000000cbc643c97d274f200cf22cf9f7c7952d00db90c51d006cece00d750a4c1c19a9a900db46c0de3a17b2100d70c317763e1a6900d9e2e081ac8cc7000d56f58efeb570d000d932d7d6937e89b00d38ff977272140a00d7117f05ff1f56000cfb3eefb1c3146e00cd954013c83e3f100c5487d1d0ab6fa50000000000000000000d567618a04efca100d56d1d38a7685c00000000000000000000d35d4e9db5c86d800d37d20f0b1788050000000000000000000cbcfe958cb773b000cf25a6e5f52b7c900db0d98a7c2623e900d7520d700fe4d1400d9b97d850a1398300d70d5c4bb5f02d300d94752b5b4a006200d57111ab99f355600d7a2296150c574600d39213c47ce59ab00d576845c7dcf03400cfb70981c53c3f000cd165564473875a00c534ca376a4df65⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨607,82982,0xd30f5a2f548a0a0000000000000000000000000000000000000cfe1dda118dc450000000000000000000000000000000000000c96c4dce1c5ff3700d970158dc9eb3db00d52d52486cfa5c800d9173d0f3ecde5200d3bcc6e70499b8b00d77a65618db484f00d3134e78ce8282d00d5b0b2fd5f9f2b600d1052bc61e3bdaa00d349b3dc9c1d31000cb938a9a1ab3a3c00c9c7b86f35a197400c120c9f1a69b8b9000000000000000000000000000000000000d31156277c98fd8000000000000000000000000000000000000cfe5cc96dc2615d000000000000000000000000000000000000c9709631794ebbb00d7f1924a9f151ff00d52f5037175270a00d77b53de32fcd9b00d3bfd24dbc44ce300d701f94855ed3f700d3154e674d05afa00d528d4d31d9980300d107353a370970b00d1c7a7a844d942900cb969f291f5164700c93cca86c4098d100c11855d53d282f7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,87235,0xd58016aa5b24ca900d1caad5c8298e6d00d51561605fe42c000d13ee4343bbc69300d35f46cb0935dac00cf696a7e112887d00d16e432a61194cb00cd283275c70432c00cdd870f315094bf00c71c3c0acd1324000c52ac1fb09d371e00bb94dada1cc2622⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨566,91170,0xcb8318ca28f99cc00cb8fe2cbc43095000cb984911d3df5cc00c7c1f95be9e6c5d00c90adf031f18cb900c922bc73793def542bf6bb4befa217bb00c1ed4fa8166c5db00c34ea473eb430a100d37ffefe785ac2500cf2ed26ad45b22e00d3063f39083af6600cd8de83608dd34300d13423c61f2b95400cb9e020964c3d0d00cf1fb091bfb07d800c931e1482ae476000cb2df1457a990f500c3847db5e199b0400c1674679790a5d800b900a119576972d00cb8668c26e0d3d200cb9332c4094435500cb9b990a18f2fd300c7c7d4d232673e400c90dccbe435907d00c925aa2e9d7e2b842bf8886517efc11b00c1f6d931631999800c35369389199a7f00d37262789503a2900cf30ea64f0881bb00d1fd3c6535e8a5b00cd90bebee2d586900d12ce6527b73e2000cba15201a9d771400cf1c4903e49c66100c934cf034f24b2300cb33ff59e7e5a4800c389427a87f04e100c168fc99ba7ec4500b907799c8ef6166⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨613,94323,0xc7aaa1ae124ca7600c7b876485a4a2230000000000000000000c3f87b469304fc800c52a37cafed69910000000000000000000bd0ff5bb61e2a9100bf3656046a5344000cfca41bb7ee9d8500cb645ba68210ec700cf2e4a067a2f55000c9c35f7bbbe0df000cd564347d5e3df700c7c2194d6fa7d9000cb39a39faa7188600c548edab6a5473f00c76821fcd795d0b00bfc81b3402be59b00bdb06cfa51a156000b52f502f758e4fd0000000000000000000c7b239f5e21386400c7c0222c2127c8b0000000000000000000c502862972bcf7e00c530bc6c5e3f2100000000000000000000bd2a21f57e1ef0e00bf425754a8065d300cfbb146e18884a300cb69947373504af00cf2644f1cda54ef00c9ca4e32003712900cd4ee6e7895aa3100c7c9d28d481973e00cb35d15dcfc270d00c54f9870f5f614700c76a4dfbf4f52d900bfd502a47124e1600bdb2017e6e2baa400b53c4485b59f12e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨658,95899,0xc3dc585cc32ab80000000000000000000000000000000000000c1338c746822495000000000000000000000000000000000000b9b0d33ba8a6e9500cd00f91673b874900c78ce5aab0eefeb00cb4df226e30d1a200c5ef6dc5935858000c97596800171a5c00c3e88f8da285c5800c75634a1bf06ca900c16163e4efa9e6e00c393b81cfc2211700bbb6c4938e3de6500b9e3adca42b7a3e00b124f326556f78d000000000000000000000000000000000000c3f3583d41b88d3000000000000000000000000000000000000c147746f5717041000000000000000000000000000000000000bb00fb92199c81800cfb41ebcd2b4f4000c79ce3b401e477700cf1b6087b79352400c7022682010249200cd3d0421c739abf00c3ffb5da0902ea100cb2262d170d587600c175c8dbd1131b600c75695afb883f8c00bbe095bffd2f2f200bd9a6fad2df54d000b15f2538ae0f72c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1543,96590,0xcbdcff6962119ee00c3cf26132ba4d4300cb33a87332d732200c3201b0942048ec00c954c3f12656fa000c11b4ca7d1b868000c7320af8390dc9000bd8e7f15224931c00c355164b945447700b7a8e03cbdcd55000b9890543ce0cb5200ad5732493cd8178⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨904,116538,0xbf0b24fa66885c000bf15e19127f96b100bf1ceec2f710f8a00b9f235f7f0dc2fa00bb27ec56601868a00bb42996d98bf3f542b192d8c6ce43b1400b3e195620c92d2800b545900b671d81d00c92a647b59c97e500c3668e77a3bfe4e00c73ed77390e8ebd00c16e4b05c8525fe00c520ed98bd801f300bf21bca0e8aa2e800c1a5334a7d9136100bb5386ec980e1fd00bd70be5d7ec949600b579717405da68d00b3a10deb6e73a7a00a9a09894650a0d6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,113928,0xbb12de18b2a81c800bb1d2424756fb680000000000000000000b7137a70869bf6d00b746ae1f077b8cb0000000000000000000af0ab5ca797db4300b125f31ba2ee2ad00c51f60e46b43b6300bf555c0aa43ab2000c33a026fafe7a4900bd6532962c94c1500c12527e60bd215400bb245201b89233300bdc10eef260f76b00b768e3083a2b65e00b9baf78a4d95d0c00b1b2fc7029fbc3100afb68cbc9c71e0600a5c602547b03f88⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,112300,0xb729e2d5958d875000000000000000000000000000000000000b34b5d2ad2fcab1000000000000000000000000000000000000ab8f641d82f4a3e00c12051feb13ee1c00bb5624ed03bde2900bf40259b248e47f00b96ca67ce19cc8c00bd31b3a76be708500b7324c36106377100b9e17ffe6c893d800b37e2384687933d00b5ebbb91b1725a800ad96077ed51c82c00abdb634614cb9e500a1a5b4978a83387⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,111530,0xbd2d3fdcea849f500b763bbedbb2599000bb5090947d89baf00b57d6e89b12265f00b9428bed749084300b3405e1f7d24fe700b5f5e0911b7c23300af7ac181eb8e16600b1e2420f3b99ee400a92a19df497db6f00a7c16b5a3736cc0009d421f38a91746d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,112233,0xaf2c699b98c2acd00af37bfc3a97915e00af3f31d1540a4b200ab18490d03f4f8a00ab4dd802b47286d00ab6c5c540f7c92642a16fb3fec529f1900a3fb0435206fe5b00a559c99a719e26300b93faccbcbfa70900b3754176bac22e200b76197d574db2eb00b18afd2dcdca21800b54beb12acb924700af4444662afb1dc00b1eec5c3f4b970300ab7fb9bebeaefe500ada8c355017f69700a5924361b1ce1cc00a3917df96ac8bf400999f4ad3b784dc6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,113149,0xab393db9a9e4c7c00ab44834d4c5e5a90000000000000000000a7325b25e2f8a9600a76c8ddd724901300000000000000000009f10b28fcb67f1f00a13876ae32ce79a00b54d5c47d2044f400af80dc94f9158f000b36e3c8df096cba00ad94e671a65124a00b1574c855363d7100ab4c61d45a02af700af052486a03cc0200a793728b373f39500a9f3fd74578dfa700a1d05e65e85eae8009fdda24b4fc89570095e24be77fb4035⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,113307,0xa75345da895c99e000000000000000000000000000000000000a36e982be5368280000000000000000000000000000000000009ba5e0d750d2e0200b15c4cef21abf2e00ab8f36426a5cb0900af7edc5844baa2f00a9a4f4c7182c34e00ad691925523946b00a75caf8224d25e500ab16f3b9d7b08ab00a3a7f687fc6330100a7149a8e6c3ebf8009db3592ee38548c009d0ad682e61386c0091c8c9957e29f53⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,113391,0xad70c8c17f303ac00a7a3927601c8b8700ab94f5a5073a16200a5b9ed10b78d2ec00a97cc8495af25fd00a36bbbd0b28245700a721aed2a131c2e009fa2f9b0554244200a30f6577b9956e900994048f510ca339009900469efb45ca7008d619ea8e711833⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨273,114408,0x9f54a6363ce6b27009f618536a7a3934009f69f946bced338009b374ebf2e42742009b728da68a1e305009b944f8b9e0ef794291a1306c8b53d2800951607f085105e60095792d70a7e6b0800a98805ac1b523af00a3b8f6d4d984e3700a7a943f4ce55a2900a1c97c6c8d2f84600a58721a94367d03009f6fbba348c4e7c00a31d46f0bc67303009ba9bb61c80b599009ddf698437235790095b5db212f424320093d490ad9011f9f0089dceb53326ae5c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨225,115339,0x9b639fae6bcd6c1009b70695322ffb7e0000000000000000000975648b9f7e07d0009796c35b6c46e3e00000000000000000008f3bc171012a31000915cb0c058a570300a597bfe372352af009fc6191ac08732000a3b77c88e981ca9009dd4a3aec90f2a600a19415735d722ea009b7956d1954a113009f2d96ad4928d2d0097c1d9b7f1e2a54009b1bfcc27da34b00093007bb453499a700911c76256a8c57f0087197dbb651db72⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨249,115367,0x9782742ab75fcf7000000000000000000000000000000000000939ca8688b50ccb0000000000000000000000000000000000008becabf8aa5755400a1a8efc9db5a922009bd6a4cd8769564009fcae29d24470fb0099e795385e0f158009da95de0dd5584800978d22eb0a9000c009b436347199a7550093dc5d141970f7700973d14483427510008deb62fe2ec4a6d008d40894e4a9d03600830efff96193ee4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115270,0x9dc178f2128c4220097ef09adbf248e4009be5bb247ea1367009700a365d67bfb90099c1f4c91c0d1de0093a0a4319dedf380097521345f1db288008fdc2a860d2d21f00933b5cce21d5cdd00897778334e227dd00892ba4e6c208fd6007d9b8cdf1fd2870⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115854,0x8f83217ac503e6c008f913ed4e24cc19008f9aaa33784a7d6008b61996141254a9008ba28ae8018d713008bc741a8ef3c76c0081582c1f076562c00852e5f9f0a5ab4000859ac2439d64d090099d2a020a9a0a5700950001fe4468f480097f34728c172835009305f9816cb944b0095c5aac855f3dd9008fa0e715dfcfeef0093475c8387e8914008bde5451d0d32d3008f115c0dbd23bae0085df8071e0d2b6200832f7778d3bdc9c0073ef30df6fecb75⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116449,0x8b80958339e2c93008b8eb4f9719182800000000000000000008764ff25dfa565c0087ac37e2320e96300000000000000000007d0d314a930300f0081301ae1a0aff1b0095cd341ade448c8008ff84c84b2add7d0093eb4182c17b256008f011305896ad7a0091be157ac387be2008b986fa09a336bb008f4768a9ebc25f60087db0e5a0543511008b288cf76df3d3a0081e4d384ccd70a4007999f352a5eb513006b85ca3d5934a33⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116486,0x8786a9493c25f200000000000000000000000000000000000008382423eadb711b0000000000000000000000000000000000007909e5ccf3038100091c54bf4a95a20e008bef90664c0c2ca008fe2ff56976c6be0089f9bd10de1aa1e008db77228f32d4b900879208e3b8e32d0008b4362012aa11320083c750bcdd90b8f008723c210da60e7f007d61dfd4414a2b6006f96ab23e5bcbea00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116810,0x8dbc0035e647bec0087e4d25b9fe4daf008bd6be0fd9103e90085eb5a8b738ad1d0089a694974f3deda00837d866737637cf00872ac5e63b122b7007f8210e95d361500081d5d36e5684f97007535057fc84b3210000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118646,0x7f25ef9b9d29ee1007f379373ff894e0007f419056df877660079717a1db5d71300079f503d65e6c726007b1ae30558052f3006b7dd7000266020006fd2eeca01832ee00713f9bf843c203f0089a7546ddeebcb00083cb250db58240f0087b6c8d7460805e0081c3dc592a7417d008577534d55fe8d0007f485e8cbcc63040081de8fa1099156f007b2f57ad22628f5007d054f156be4180007172894f93ee9160000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121425,0x79e833296f592be007b02779a4c082850000000000000000000750fda91150d25a00758715377f8f41a0000000000000000000671f9e328b9c3a9006be17c8a440b82000857a8c2f1abe0f5007f9670bf185bd4700837e379577bb1ba007d841b501d2fa0500813b6e76bbf38b5007b0bfa199d891b6007d84e03cd72d4700075d0758640cb5ee0077c60b4c05894a8006d7e15e53f5cfaa0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123816,0x75932efb6d63a870000000000000000000000000000000000006fddc95ae77121500000000000000000000000000000000000063289528c89a6f50081405cdc63477ad007b550363c2f9f82007f3cc0082f1433600793e144ef5b08aa007bfd0764308b41c0075a7488515c2f690079323e1f9ea90f00071539ee128956a800737b88e1f04296000691fcd92ae382890000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125847,0x7d039473969ca2e0077124fbe2d790220079f7f4ee12be3130073f4ee4e97f6a7b00778a0ee68f71b3700713fcbe0b476bfe0073c65ba52175d8b006baef50735b8e67006f12d992db00a03005f628ec8efb3b6e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 37444915094227491834060677335784073352345750579786206945839401

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

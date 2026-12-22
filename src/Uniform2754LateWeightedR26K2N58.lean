import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,26⟩
def factors := Factors.ofNum 4285 5267 4462

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨58,65538,0xd5cf67bc92ae9c4000000000000000000000000000000000000d72dc0dcf6ad7bc000000000000000000000000000000000000d75f60eeda5944e00d90d897d372a9da00d505ef68c95d75000d967c2d4bef0f7500d55dc14cdda122100d9dfa225bee9e2000d5cfe9726fe4bf600db3ecb9f2967a8d00d72f63b48c4b4fe00db9f92dfd31848000d76b80f00672d5100dbb8d160f476dd500d1bd1ef2e1b0182000000000000000000000000000000000000d725b6f56dbfc45000000000000000000000000000000000000d77e47aa8d411c8000000000000000000000000000000000000d7bc0ac46b33f7400d57a22f380d5af800d54c3c1b349425400d5f8ab36f31979700d5bb848f66886fa00d750445b740a64c00d7260a5af371caf00d7be682cd72ec3200d780624024f4ffb00d92105d97f7e3ef00d7cba22bed1916400d91ea131b6009dc00d1e7ce431ae47d6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,65538,0xd7a131f5ec6b1ae00d7587468d1ad7c400d7c5a00b91a662900d773880cc5d043600d7d9ef9579367f900d778f69e3df6b7c00d7cb05b80fd990d00d753950997ed6a600d764c5837d5e35500d56eb64588f73f500d34d1a457304d3500cf509eb906fe880⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69123,0xd5e7d9577c76c9000d5ee84c3ee9449b00d5f2e62700ab36f00d5248b162bc7a4b00d53c8d85c0fd81100d54a3bad830850a00cf48406865238e400d175477fade0c1600d1e6cc2eb7cc0fa00db84d4e2d92e53300d7541b1bf36249300db66a26da81570b00d734d948c9b26b300db333ac94c3fbad00d5f5e225535948500d9d20302f20928600d552ea051bca15600d90a435e244e6bd00d31622c809fa0d200d3451753fe2c21f00c94f49c7117aee400d5e50dc8b9b89ca00d5ebb9352bd61d700d5f01a983ded0aa00d522703c1bb69ef00d53a72abb0ec7b500d54820d372f74af00cf3e9e4bf23a0ff00d1707671746c02300d1e1fb207e5750900d916c30fd24ea4b00d752577e8c4664900d901e439b9d571800d73338221bf300800d7bb1c52ad1a27700d5f31696909b1bf00d75167cf226de0b00d550cf2b0bb90fa00d58225a2c23ee0c00d313ba40ed3fad900cfb3c24c5dc05e700c93ba05e838802d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨600,76421,0xd3db78b94da841d00d3e2626f09104110000000000000000000d1eeec0367feeea00d30b3219e3e4d850000000000000000000cbd73a8a437a45a00cde2b93be27898400d9f5d5b5aa3bc1a00d5a79cb374c184000d9a05d758a74ded00d5582fdc8fd9ece00d93bb86ddee0ae200d3e7266c32de4bf00d7a17196af070cf00d318289bb3465fa00d58f3e44a06e79900cf5495c612789b800cdc2448cbd4965b00c58984082dae9210000000000000000000d3d53a60b48175e00d3dc1bd064ac7560000000000000000000d1e635fdd3cc86000d306c17d7ff0ed80000000000000000000cbb45aaa820398100cdcfcd7ead372e200d76a3dde5ec235000d5a2f049f90d41600d72db78a1c646f200d55433073b53e9600d5caeefbbe72eb000d3e0da2a8c2499f00d530c2c1a3fb94200d313aa4a6c6046700d324622242c246600cf4aabaee37518000cb3e3a9a9ad130500c541adddba3bb30⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,81676,0xd1856656b5b7735000000000000000000000000000000000000cf71069f0dc4f06000000000000000000000000000000000000c98668e9fafdd5f00d7ef853d15771ad00d3981bb106b9bee00d77f520dd85294700d333d1d1b90f00600d70af62424ef2c100d18a84b0235cfa600d53d97144ce699c00cf8bc896e28487f00d303bde3351539900cb64d10024c196a00cb0c6bb6b306cd200c180523a2523ceb000000000000000000000000000000000000d17bfffaeea3a1d000000000000000000000000000000000000cf64b1d027a6946000000000000000000000000000000000000c95b980fb9c86c300d56751a65e886f700d3906d0586de5e400d51739eaa4efdae00d32d849957a032d00d38643b33be90de00d1811018694a4f700d1d2e206f7f174500cf7f2b8c98f369a00cf7ffaeb9b635ce00cb4ced913aa42d100c77f2bf5a18880200c137e2fd63f9a11⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,85921,0xd32a2e17a64b84e00d1412e06e0592be00d1b74f772bb0d3d00cfc72f26c2d5b9300d11e5e7dabd3d0b00cf09fc2118a539700cf3819c2fe7078400cbcc44996d6150a00cbb8fdda4eb26d700c711efd735f999000c3a7252fd85c8ad00bbf4133e01cc631⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨310,89787,0xcb3332ad071daaa00cb3c9c301b755b000cb42caafbe975f300c7869e3727b151b00c7c7b3e960f159700c7ecc984d0c527a72bf9fcd4b061c0e100c1faa22e2e11cec00c3521da8ec7d82300d31cdd2e7b1e83300cdc3ece7f61322b00d18c2c18eb5257900cd2f19c1b34de5a00cfde6ece1c56bd500cb4700d50a425a500cdd314adce0e33200c90228e926dc02900cb11344009546da00c386037c33b95b300c1bc24a929a5adf00b96521a8a7538b900cb33f3d749d5bda00cb3d5d5a5e2d6e000cb438bda014f72400c78801b107883fe00c7c9176340c847a00c7ee2cfeb09c15c72bfa7f380621903000c1fd4ab9fa36b2900c35371eed28ff4200d171acbfed9fea400cdc4dc0eb4e7ba100d102a7a1e41b8fb00cd2fbcb0ad1b2e400cf3a04589a0c9dc00cb47c1ff4cfa6d500cd35cfc07d603b800c902daa616c779b00c9738168417d9a400c38757c219cbcd100c12a72cad025d8a00b968cb47e8269ef⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨424,92689,0xc76e982d568d20500c77949fc2a55c300000000000000000000c3e19df01cc43c900c5162cb92166eaa0000000000000000000bd59bb4521291d900bf57c8f4058d04400cf6b73c7533239900cb1c96ee410b33b00cde9b481cb84f8b00c9715c1adfe745900cd1e6b7d4966f9200c780bb96941080500cb14490e95d4e9c00c52f141f1bd5e0f00c75e9ab08803e9e00bfe736dc531347800bf2f8431587b61c00b5d1982205544260000000000000000000c77031b5530241a00c77ae7fbaf664850000000000000000000c3e3da2af00d15a00c51759166005f020000000000000000000bd593eceece23bc00bf58f90c868474c00cdd8b8f2600e4b300cb1dc7c13f3994d00cd407ae37c5c83500c972e7a487a299400cb789d8f9888f2900c7825ca12e11b0000c96e465845d3a8300c530498722fe7b500c5d73f93f5efbf200bfe8a719d33d0cd00bd9aafb1b33337c00b5c1ca735d4fb56⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨456,93965,0xc3bc0df66c5ad54000000000000000000000000000000000000c13c9b592f47215000000000000000000000000000000000000bb243c6892cf3dd00cbb702b99712ad000c755cfbc58c1e4600cb2443252f154b700c5b6c319522877800c9531ed0013541400c3c6141aa36733d00c747ce4a0784ca000c163af409a9cc1d00c3a7fe1e6b18f3200bd02d55c241538000bb719964e70305b00b308c0fbddd14f0000000000000000000000000000000000000c3c6f718354674b000000000000000000000000000000000000c145fc3e2f25794000000000000000000000000000000000000bb3554dae0e095200cdf5c3c54e8300900c75d8396bbd0e0400cd4e0a1e47c83ed00c5c0ae953e8124100cb83987f8ce175f00c3d105766c733c900c976a9eeec87ed700c16d28eecba44b000c5e4999994380c100bd0c2a6062d457200bda66e6a2b689c400b30579ae44fbcd7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨986,94451,0xcb295d43f18733700c3a58219ded320600c989ceacaacba5200c30d7226c05aa8a00c7c573b24653b3700c1154269b2f2e3f00c5af05bfdf91aeb00bda51d7e4dbf9c600c3096f08cfe1ba700b90ab54b24de26300b9ce8944673bffe00af2b60163b35920⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨586,100388,0xbd59726aca2219000bd64ae08d8039df00bd6c0ea865df9f700b99b9e454ccb7eb00b9dcc9ec6ce84b100bb00f60549a705c72b30aca5c2e5146d00b51143c84257c1b00b567a2c230857cd00c5d61f98b35a23100c140c133896cd4f00c5247e0863a8ba300bf8033587d9766300c33b470ab37ee8300bd71155d3afe15800c1169c9914d251400bb0cbe2431f94c400bd39f10d830b7d600b59c7edc2d1f55000b52f32a2a2642fc00abb6cb27f082c38⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,101517,0xb9a10b66fe871ca00b9ad51751f787410000000000000000000b707d4c2e923ef000b72e1156e2b8db20000000000000000000af991434602db0c00b1764338c0f6c3400c31de8ca5a8537400bd7edf66d6d519c00c1607d822fbf94400bbc7273135b8cb500bf7b31c905709ec00b9b5de47162fc1b00bd55c1963ed5f4500b74786893e00db600b9a3df52ea343dd00b3059ce7fbc5c5400b18864a1190198500a905e5ecd9d6cd3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101667,0xb70430c1c47c883000000000000000000000000000000000000b364bc38b5595ab000000000000000000000000000000000000ad510601647373b00bf5a70c2c8cedf000b9cc31a67504b7400bdab581e900062c00b91225d6c5410e800bbce4918961c31500b709e9dbd5fdaec00b9a53eadfdcadca00b38d9bf031f0d0a00b705c9114e4719600af1b89ade75bb5000adcd5bda70fc6b000a51d9606b3f5bd5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101860,0xbbaa552f5c3b74b00b71874f971de62c00bb064321a01a5ad00b54d22dcf2d15fd00b91a1ac68578d5100b34030ec54af16900b5f8bb5883cd7c400afc91ebd875fba900b3288aed342847d00ab1034f6d33a05a00a9fe1aef32b1b1f00a11315b55988fc2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,102963,0xaf5f0bbb1a747d200af6a6049b60120300af71d14a75079f600ab9869d61c9a0bd00abd90d943f6783a00abfde241d3b147072a3e7972c16b321400a704d1c5e6cc0ae00a759153f45b6fc700b9079351d6b982400b35591f63bc795400b73fe33f238461400b18f3f495ad72aa00b550b23b681319c00af76e328155396300b322b078b72493700ad0aa0add71177a00af3f4eb7d17073600a78ca72b391d8e700a7261261f1778be009d8c2f637b9bcb9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,103860,0xaba7d506cb6c26700abb445bdbfc15a40000000000000000000a905b6f20b9565100a92ba54e19ab38e0000000000000000000a1906928ea26afd00a3689c5625db13e00b53d9db05efc78f00af9720443ea9e0a00b37ed00a5394fcd00add9281e8cddcdf00b192925dd57f86200abbcf00aec336e600af6273ac0b63f2800a944e660703ef0200aba869d971dcd8100a3f8d9a0cf827c000a389827a4bc76780099fa76a1d51f93f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,103937,0xa90859445f84895000000000000000000000000000000000000a56244131789dae0000000000000000000000000000000000009f4cefe0e026a2200b18008ebd9e698500abe8e39f54a044700afcf60dda3d26cb00ab1cdc2905cab8900adea33998ddba3400a90e2887afc717b00abb4a5e2953a68a00a58ad0120f6e6a600a9092fcccc4cb0400a113d45d1f231c1009fd7188a7bf64340097183f5e25d8fa0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104079,0xadd7c2358bdec7d00a929aa6714556a100ad1c0a71c2a1e7000a75a0defc3a8a3800ab2b0b0ebc02e6a00a54590908445e1c00a905ed75a58053000a1c7707e5e89ad800a52e0a4ca79da6f009d0e4dbe5ce761c009d05efcc8a9bb280091fbe98820cbd41⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104782,0xa16980be4eadf8100a1748839f80aaa700a17be47a223ee8e009da7ca7ce922e59009de5e8558b3f46d009f0482fcfbf57e50095ed32690ce8115009917098eb641b650099651099914519f00ab1ef698c5ae54b00a56924e1347faa600a95654179c77d3100a39eee8d9925f2400a762cfc9560ff8800a180c44970c407700a52e500a044c090009f0f8bc3c80e41000a14b5a9078422ca0099968dadc021c3c0099159f0d534581a008f7463178a13d98⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105063,0x9db7de54918f878009dc43934807521900000000000000000009b134b239f5db7b009b389e22faefce4000000000000000000093980e28fde604f009588069012125c700a754230155e66d300a1ab949eb28f34000a5959102d99c586009febd4f480752b200a3a733a15dbb7a6009dccb31276777cd00a172dc66915d1c2009b511172a5896ef009dbe20cdf60354300970a9ea975a914300957ae457a047f0b008be6c8e0e134421⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104500,0x9b0af71ca1f97910000000000000000000000000000000000009764bae6491da09000000000000000000000000000000000000911accdd8c7862e00a38c05b84f843c2009df22a3d20c2fd400a1dabe8dc524c23009d2079a746e8f24009ff3d226c457954009b10b4b94023afe009dbb627663a22e000978d25b58f13d29009b0b8e0071aa0db00930d1e39a35351d00913e3c1c24dac280083ade6595a6ddf1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104348,0x9fc2ff4fbda81af009b1b80f7ebcec71009f0e1d7aab3df09009947aee1f983875009d1a356ebb5953d009730eb976aaf4cf0099e6f17deb8111b00939d0b932b65b52009709b38731a59ec008d5dd2890fd639b008931a05d4fdb831007d0dba81cd04d15⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105590,0x931f14e53c186c400932d2e06214374f0093352986327bfb5008f0ee48c6443e46008f5542019b1215b008f77e65e8bf107f0083c30de6c26a57a00890aa436c2f51a400896c2872ee03f61009bf79512a6ff8d100973af9b306dfbed009b283835a9ec23f009563bde1735784600992a07109c15b3300933a99ec80384f70095dd73505464faf008f8dc8f94f171ab0091b2c719e9e4de60089a5cf25050dbab007ff59eb22adb49d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107522,0x8f23c2823e777e7008f309a9469c622600000000000000000008b148207ed43da9008b5a69c0d34befb00000000000000000007f53c0d33d78a98008512f3ccd0a75b300990a1d325b65aa600934a5a397cb3242009732f52f7c2f4ff00916d13a7843e3d200952db926577e24b008f3921c15446a6b0091dde0436feb108008b8588c6ca33c82008dd3e57d1c26be50085b357b0429e7c40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108781,0x8b2a5f60cc3af350000000000000000000000000000000000008732b13347e353b0000000000000000000000000000000000007b5e57c8eba3e9700950e8613f550d54008f4e2a5bae0fdb20093347fbb05670da008d6cf8d78c0c19c00912bc88d922d950008b34aa300f12c71008dd79e2304ab83a008773efbe80484790089d1724f3799776008148b2ffc16ecea0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109751,0x910c5407e3bd38a008b4a31f23463455008f2eba7288bcb67008964180e0542f52008d20c169ea77eda008724ac339add0880089b3ce5308cfea500833985a3af0d85500857adf2244e49eb0077a2d3b0124ddc70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8029826898249415059019974837384287131241425483412246456238002796

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,27⟩
def factors := Factors.ofNum 4255 5077 4405

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33ee6f9f42500600d33ee6f9f42500600d33ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨42,65538,0xd5d686f8c74d93d00d5d7455c3bb9ad60000000000000000000d730b83a98053b700d7334c469cfbf490000000000000000000d7542efd3e2f95100d767fed2baf5d8200d911fdfc2e2630a00d50a403a63e5f5b00d96dbb1452a045700d5638b3b18140a200d9e7bd53d1ce64c00d5d7c71218efd0900db447ff3aa4b90c00d734ef1e3299c8b00dba86701f89c0f400d7741ed3e70f68500dbc98fd444d543500d3206a7762d036f0000000000000000000d71e91d4913d02400d71f07d2e45c2100000000000000000000d772e1b625839dc00d77613d74b6aae10000000000000000000d79c6f3d85f9e2300d7b4fdc9d43261300d572855dee646f300d54483e3db9a9ac00d5ee892b2df822300d5b13f97829d03200d7499dfdcc2741300d71f5836423cb6300d7b6044e1fdf4e900d7781aff230ddf000d91c90d28fbea1c00d7c40535482bd0b00d91f9c3e98a591100d33398b61cbda6a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨54,65538,0xd73c6620f54d7e3000000000000000000000000000000000000d71df086fca2cbc000000000000000000000000000000000000d526b60d90118be00db384c265d8ae6a00d71f2936def58d300db540992255702500d736b96e37ce5c600db64787479eb22400d73d5ccd2a9e5a000db5beab22ca253400d7224721a6846c800db172a2b27633fd00d551f39ba76e49300d762d24538d686000cfbdef3e8ab1237000000000000000000000000000000000000d7815a89dc2d6e5000000000000000000000000000000000000d75bcb8c13c5736000000000000000000000000000000000000d562ad9193443c100d7ab5f4ba51dcb400d75e04ee8f6656200d7d1f0672d1670e00d77aa8a7653162800d7e92d9e5bc541700d7828c4a300337c00d7de811a642d6c000d7612c24a876edf00d77f294e386c9ce00d598464dc2995f800d3d00d7c6e8574300d10662928ab1714⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨157,68688,0xd7cc6af9c01853f00d76700e57c073fb00d7ae4d0c88b036300d749ddf744fad9200d77845430f0238a00d711eb77b766fc600d7284c01aa0a2b200d582693a0d72d3c00d56c7236c513b7c00d34e1aed367dd9a00d143edb5dcb213d00cbeb5c69f58532e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨352,75471,0xd5129b8f6ee608b00d5177441bf8a1e900d51aa31c5f736ae00d3223837d65fb1e00d33d8a4197888ac00d34d1b5d1c383bc00cd283dd451192bb00cf52ad512bf546200cfba1a056495b6a00db1830df040c76500d5db28f6b04230f00d9d7b0219ba1cf700d5884751692ea9900d96ceb0175bf7a000d51cce43f1a4fc500d7f0ee3f9db182d00d356fc2b86edb0900d5f9d48ebf21f1c00cff965fbf89e51500d10897bd3d374d200c7614d470aaef0500d5108ab587765f200d5156367d81a75100d51892427803c1600d31f71da5b1a8a900d33ac3e41c4363600d34a54ffa0f314700cd1d13a29bc5caa00cf4d1838514b95b00cfb484ec89ec06200d7859412c05da9400d5d7f4e8be803af00d7491b88cc79f3d00d585998244c818300d5fea18fe48cbd000d51abd6a0a3552d00d55d219803c035000d35435ce0ba889300d3644dd10a7c67700cff3d0e31df4a0d00cd5be0ebe25b2df00c74c4c413119c84⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨522,80318,0xd1e83a8e3a9c93500d1f06d8a20128c40000000000000000000cfdd5ce1ab4868400d1036d65a1121e80000000000000000000c9e5a06b0150f8300cbd38401559500500d9264c02db21cf000d3e7bf6bfdfa0a800d7d07d54844c64600d3785994e3d3db900d74da3951f54d7500d1f6185777b641a00d5a1ff6371f046e00d11117b33d25c6500d37cc2e5a6bb71000cd44068395cc2de00cbf0afd8076a2cc00c3c05c8417604310000000000000000000d1dfd5b9139bcf800d1e7fc7a2f146cf0000000000000000000cfd235af2a7e66700cffb7aa57977b8e0000000000000000000c9ba67daac7696700cbbc2f8980e3a7300d59af2bc38b65b200d3e0c7936f01f4100d545a07b6c280b300d372b25cb3c395300d3d51a6f9c1a88a00d1ed9ef28a6858700d3272a1be3c9cb400d10b558e9a3e51900d10dd46fa17950200cd37d594c678ed100c954462534c55d900c36bb8362881cb4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨488,83848,0xcf8522f003ad9f8000000000000000000000000000000000000cd69b40f3c82707000000000000000000000000000000000000c7abbeadd1a45eb00d707d7c1ecbfe1600d1ae4b13f61cc9f00d58e00017915f8700d13c4c2899ffb5900d50e2796939572f00cf8a9c6a0d0d50400d33a9705f0377e300cd84bd892f8d19400cfff39c09a2732500c96b8598a480db400c93b829da7ded0600bfe22dd6aa665b7000000000000000000000000000000000000cf78e84433eab4a000000000000000000000000000000000000cd59f283d5251ee000000000000000000000000000000000000c775282d6de7f4800d371812d680289100d1a3d02e396d22000d317f8ef59a0ca100d133e792003586200d17d4d87bca468200cf7e4e63038910600cfbe67197b7c59f00cd749eebc4ae38800cd6caf4b945096600c94d3893c5300b800c5b338745a6daef00bf79b525bbafac2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨407,86946,0xd1277850a68745300cf4584ed9f2d84a00cfaf0673d19eb4000cdc88500376c2d000cf16d79912b16dc00cd08b2fbca757a800cd2fe5ff249748200c9cc61bc57090b000c9b88db9e5ee6ab00c53143144ccae4000c305d33f09099f900bb5339841b07b70⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨276,90005,0xc93ae5c541c06f900c94443a2a92f03d00c94a6a7c04db44300c5a242da24cd39b00c5e35cab1a9fcd500c7043a4fc1f74058cbf0bf188d566b5e00c12a0a473b6573500c1888942906ffa000d12141f9fbe12d700cbca78b023fb24c00cf9207b3633d8c900cb33a02257b272e00cde77299fa0d46200c94e9b6b26ef11800cbe33d156e9c46000c70fff352e1f2e200c92ac854007c0a100c1c25e5799b829900c12b6625c2c3c7300b9059bbcd82e2ce00c93badeb263b81d00c9450bc88daa16000c94b32a1e95656700c5a3b9468bdbc2f00c5e4d31781ae56a00c704f585f57e8508cbf107f59c321d8d00c12b9009d3a5b4f00c18a0f0528b03ba00cf6fd0fb9a5109b00cbcb70eca6b837400cf012531a7f1c7700cb3448a5f5439bd00cd39542e2bd042700c94f63910b6a23d00cb39a648135f21500c710ba6b61a672c00c78c058e60e96f600c1c3e41a31f86b400bf895ef745e9ca000b908141fc042857⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,92259,0xc5890ed096b1b0900c593e9c2c87bbce0000000000000000000c3115ee4ec454e600c337d9b0f9136ea0000000000000000000bbd86cc53867d6200bdac208a6ccf47c00cd78d47db5884cd00c927a6708f269e400cbff5dbc1d0526600c7832bd5671b13200cb2f44d88e4fc5100c59b773235fc7a300c92c39d3785f3ae00c351760b0b077e400c592ad4fa803e5600bf2776c902a1f5200bdb6505167cde4e00b570c33272e09c40000000000000000000c593aac10fcf29900c59e8a5420f3cf10000000000000000000c31ae71c62fc8ea00c34170eab40643f0000000000000000000bbfb9a47b995aa900bdc13ed2712b76800cfa5f4afe34d67500c92ebb07e6c132400cf1e4d26d5ef66400c78c7e42d4654ae00cd5395ef1d1a82900c5a61aeacd5996c00cb502da0334162400c35b16caf01b43600c7c2e5e0b9fa9cc00bf322aa9993f05c00bfeacd5fa76424d00b56770cddf86620⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨792,93058,0xc1f4c6792aca648000000000000000000000000000000000000bf79f89c796c139000000000000000000000000000000000000b99f3db0d72f72400c9d8786e2afc7b600c5715da527315f200c93e71052e1e5eb00c3e10f0cad21aac00c778ddc08ca7da000c1ff47b0aa079b000c577b58b7c3514400bfa3813cc7df75f00c300f26a42747fe00bb5226a77c18acb00bb1be1ea45e1db900b18dff389a6d71b000000000000000000000000000000000000c308891f587c8c7000000000000000000000000000000000000bf96277e8d4d61a000000000000000000000000000000000000b9e4b0bb01108cc00cd08864d0e2923a00c582fd068ada41700cb64933df4ec31d00c3f8fdb5052236b00c9a5ff0ea37fd3a00c30de00b753fd1500c7a4b360f84ccf600bfc03709bc12b9400c51fb771cbf9c3500bb78864af5a109e00bd3de0affbd02fa00b3043e29f955e99⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨871,93257,0xc948c7f58fd570800c1ee0f982dfb2a000c7ba2d547ecd61600c142972bacc281000c704929ac9f632d00bf58a247294982c00c5008665141211c00bd187816b2f1c8400c150aacf957ec4d00b7ad6a6ba2c046800b961c430f6d8c0500af2967e7bc9594e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98203,0xbbcbadc1754b2f900bbd9599a265a4e200bbe25433816690a00b92dd5b65a0731f00b958a23bf2a2b3000b971051c60a1da200b1d2d7d6e7dd85400b3cd6a23418e28000b52bc06da1356b600c51cdc720f4a10600bf8855597a4c32500c36bd06b0c7127400bde419adc6728af00c1977a91721547300bbe87238a8f6e6200bf7d75d69d1378a00b9807e9dd4ea66c00bbdf7a49fc2970700b55601e53190e4900b518b2dc6faf7ee00abc25b1ead1479f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨330,99114,0xb92da709988c41200b93593421fb294a0000000000000000000b5a38f4303dc2e500b5d84ed5cc1a95a0000000000000000000af7cb9ceb486ae100b14d712a952683e00c176c99ddee77b500bbfb9a42fbf7a5c00bfdb278c1a12c5900bb3766ee1adc9d200bf09f8e7e37d2da00b93b1660ceb6ea400bbfae76f162f83a00b5fb5942723994c00b95458cadae169300b1c6d5671f26f8300b185a70ce60996e00a91dc7ff6bc755b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99246,0xb59651746053fc0000000000000000000000000000000000000b32d8791720d9fe000000000000000000000000000000000000ad4c2b5a379ae2100bdedbae8115152900b94b824d125214c00bd390653f50fab500b79753a76a2b9fb00bb5fae3c06e68c200b59e37ca5663d1b00b950dbd1c9314f500b34b2315a5f795500b5c2f5a7e775d8700af08be60b760cbf00adf56766b3d5ef500a54f43e2d53fc28⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,99601,0xbb4996adaf0fb7000b5b5e126988c71f00b99ff33e889417b00b50b86b8eb055c500b7cf340cff19ce000b30c947fd2b76f300b5b20b232f101a500af9a234a093aaac00b312712c070d83d00ab18edb26a2dea200ab2b5131a7c353b00a166cba4461a9fd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨323,100835,0xaf3e969c93b3e0f00af4817a2127540900af4e55926ebfc7500ab9071fadee062400abca70f76273e9a00abeb7c939e358d38ca51d6a09e7fa6c200a7205943b4492d000a7774fe5959ce9600b7b83613fb0844900b31fd0ce21bb4c100b711a237d861a9700b1599eb1d84a31b00b529e65f760967000af52963cb12c7e200b30dade19f771f800ad003a5ef8f702100af4253f777c160100a7ac88d026cb63d00a76ba44797cc208009f1215ae1505505⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,101803,0xab9d52f293bfe0600aba85127a5a12150000000000000000000a9141096eef3b4100a93775ea368853c0000000000000000000a1e855bad6c903100a3a8fe2f5daeeab00b51de3d68ccb2a300af717a5a794a15f00b360a84be3458c000adb8bf7f6bf1a5300b17f317dd16888900abaff733c09481b00af60fcb98b7ca6400a94efbf7adce7f200abc732a7d3b486700a520bbe7a449dbd00a5020f7decf8940009b703d59b2d7dc1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,101941,0xa91434b0dc47bf9000000000000000000000000000000000000a58d3bb0badbc4a0000000000000000000000000000000000009fb2dfdae46bf8e00b174619a2df2afa00abdd8d55a459e6d00afcb858f920205800ab1d5bd91a12c0f00adf5ac6658fb63500a919a52c0b7453100abd2651fdbe989e00a5b4b09a8567d5b00a92f3cedd74428c00a156763015c61b400a155cfbf205327d0097b9b9f150baf15⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102151,0xadec2207307ffda00a9389e9cb49bf1900ad2ecf675ac859600a7746b1fa9b382b00ab48c080f1660b700a56c73e1da4f14b00a92ca76fbab607000a30ff907a282d7800a5750b7f1f5c265009d73a5880b9fcf9009d9dc9e7f24a2210093bf023f6bc42c5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102846,0xa1b57de774c616800a1c1d6a551867bc00a1ca13f7420bc65009f148171a7f50ee009f39997adfa9703009f4e91c90dbf250009787dae4edfa23d00999a0e2b1c2374e009b02ab26bf4f46200ab41a92aaa10f9c00a5978e045fbbf7500a9883d88016d00200a3e0145aa3cc38b00a7a3abbc0d2b24200a1cf88d2dc15f5f00a57670f55a61afc009f5bbf8119ce52900a1be3a6ea675495009b24b0a6deec5950099e0f942151ba3b009155376f443ad71⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103096,0x9f107d969dbf561009f17c5d534b65a100000000000000000009b66921895d45bf009b94ef69215982a000000000000000000093fa69c178731760097039d16900a7df00a78bff1483e925800a1f4697dd9b5f0400a5e19bb19debb3c00a12649d3b25078500a5022d2aaa692b2009f1cc28c4b9ea5800a1d548221769827009bb3429b6ef5abe009f29067f37d9473009767154cb65d9300095c6b00b6485d6c008988ae6bc6e91c2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102961,0x9b4a22324956d7b00000000000000000000000000000000000097c195ed05b7243000000000000000000000000000000000000911dbc284194f9900a3d50a9b4918a2c009f282cb15e0572000a31d9fc75b9d138009d5d0a11f479ed600a13295100b65915009b5118c1c721155009f15bea6114a6120097f4967e33fa84b009b526feb56bbefe00934060705482b24008f177062c4bae1f00832a23f20455de4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103445,0xa113a949864509d009b5b6ccf33b854f009f4cd4a9ce92634009994c3f7858e4b6009d5e0b84217805200977ad04949ee542009b2d907ed992a520093fa7e10ef403d000973da2f12979865008d5142494dd528a008714c7bdeb890ad00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105524,0x935c5bf3fa92d9e00936ddfb495f6bc8009377ca6ba938d33008f327a2c52bbfd4008f88c2fd966a478008fb33dbac4160810083a0bb30f91d93c0087fd998468f1ddd00895cd06e7d6a2a1009d371dad29f784d009784ddf016b3bb7009b6d90d75a547cc0095b60a3376f990700996d355148128f400937e8c3fe21eea700971da5599c52ee8008fce13dda1afa9f0091d91d66ba2dc990089946515e590a8a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108298,0x8f53614671e6639008f631ec182aab3600000000000000000008b24aa7e4577a95008b783cbea68bde000000000000000000007f39e64d767ba9e008506bddba9d9d98009944dde3c4166dc0093919efffe82aa3009772fd772f16ffb0091b643165340b4e009565c2916631bc9008f6d913d423dbb0009310dba0111d60e008babc1a5c415add008de94d6a1fcc18e0085a0ffd57e6877d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110217,0x8b4b79e850dfc5700000000000000000000000000000000000087388636cd3b41c0000000000000000000000000000000000007b43aef89ce762700954065584ccc5c3008f892044a48306d00936783fbfb334ed008da52d5fd0e384d009154694abfea0c5008b57c41d7b099be008f00fb8a2bfc3800087848582c54549e0089d986fb99ba83300813a1a01d494b6d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111503,0x9131467ae422866008b74b33548a8fe0008f52208c6dc7df30089897547da33e6d008d39f53835feb77008738081566bdaf40089c86fb1e84ae69008339bfcebe429da00857ad6236dbd0d3007782f4c799157d40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 66332627787459876485927617059595903660324598864826596420999319108

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

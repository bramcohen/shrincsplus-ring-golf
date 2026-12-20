import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,32⟩
def factors := Factors.ofNum 5213 9606 5879

private def p32 : Recipe := ⟨0,65537,0xd1791d43f17375400d12db103278f91000d3791d43f17375400d32db103278f91000d5791d43f17375400d52db103278f91000d7791d43f17375400d72db103278f91000d9791d43f17375400d92db103278f91000db791d43f17375400d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨497,65538,0xd7b21804443bdc700d7b36da35d97e5c00d7b44e015f8c82400d7e6947a5c358e500d7f13ec8f23095b00d7f7527a03362a000d72456eab320b0b00d77a5fc4a3d2b0c00d7a911c7f3436f300db1d51e59cc67e200d7134b63ad0868100db6ecbab7d924f300d760975825bc2ac00dbcc9cf026814b500d7b4e6dd80cea7200dd152e196baa01d00d7fb2da9aa8459e00dd2b716dd64d2e400d7c5a5bc888044800db9ecd396fe2c5700cf9c16228470acf00d7b324d19aa8c7000d7b47a70b404d0300d7b55aceb5f96ca00d7e7e28fda14c9100d7f28cde700fd0600d7f8a08f811564b00d725d5d495ac1c400d77bdeae865e1c500d7aa90b1d5cedae00d96d9d0644790e500d713e6d60f1ddc200d9d6672080c9e9700d761666c227406d00db27a689e35e5db00d7b5f3aad73b91800db641caa7f4575600d7fc7bbf286394800db7e908a8b8f47e00d7c724a66b0bb0100d9e9f28b0bd19f500cfb2e76f4067633⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨648,65538,0xd7a3734c9abeee300d7a61656541bc450000000000000000000d740c5451e5602400d74c4d32ce391cb0000000000000000000d320beb09aa313300d3cba497905fca900dbecd28cfdd99a400d7be0a91e31efce00dbf9e7f19dad76900d7c52b3f44448e200dbeb4d20f15bc0d00d7a7e3aa98c6e5400dbafa5827d120e800d753b766e19d05e00db212f2a377a63500d523d3db76c16a700d3c6b422d60e08800cb751511d79025c0000000000000000000d7a5bbebb023a7400d7a860833cea7d40000000000000000000d742c0917e8fcea00d74e4f31561b9e70000000000000000000d324aa50403c13f00d3d00628d975b2100db401213e2e39db00d7c031ff317560000db494263339049d00d7c77677aa2afcb00db407a6db7dfebf00d7aa2ee68ad202a00db1a7abe7e43e3f00d755bda52741b4d00d97a526af0333eb00d52628bb7c56b3600d31abaa667aff5300cb367d37320a9a5⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨337,72065,0xd5d222074abbc79000000000000000000000000000000000000d50f83d6b234e23000000000000000000000000000000000000cf8b8c64072d73300dba06dd2ee56d7400d767645f29ba2da00db6eb9150ae824700d7367a357c44e7c00db27f86e401b36d00d5d5f5fa80dd5b600d99d973323e340c00d51bd04b2bbe24400d795e4b0064099000d141665c2d58aa600cfb50ea3f1fc04800c5fe2012968ff1b000000000000000000000000000000000000d5d5bcd70a7eef8000000000000000000000000000000000000d5114f65090d04f000000000000000000000000000000000000cf8602a8d73926800db11052dc14843100d76a21ba63b842000d9e2a10c30c11fd00d738e25bbb8e12600d986d9a0e9d3f2900d5d995b43ac747100d9127d3bbe687ff00d51dab2843c490e00d70e366fdfc58d100d13f42a08e081b900cf166768279eca300c5d94a606f9dcc4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,79569,0xd92c5bf12f49fbc00d57da6c422d9c2000d7dde362d9d2bae00d52629d58298b4800d7546448ca0080700d37e44bec1aade200d59914f5daf9c0d00d178db20e20078b00d342e3e31e6dfcd00cd115748f4c241b00c9c27e6827d917500c171393d4249a1e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨560,85513,0xcfdef01f79dc73300cfec7707690d5de00cff5595dd69b70200cd49617d274a9fe00cd7eababecf6bd300cd9d08cd199a9af38c50c84d6453266200c7b7114a21d365f00c93025fd60f710a00d77f3bd38b9e31200d3360e327d0be5400d718603cc47fd9800d1b7169411d24cb00d567993eeacc5b000cffb66db87872af00d37812816cafcd000cdb04d59b8ce42100cfdfeb07b3e30a100c963eee9c4fd85400c712458ac624f4300bd988915773b60500cfdfc4b0041e87700cfed4b97f34f72200cff62dee60dd84600cd4a39d9f083ff700cd7f8408b6301cc00cd9de129e2d3fa838c512857c5957af500c7b8f7bb350682300c9311935ea909ee00d5fc816cb3c67ef00d3367e0b1860b3f00d57629f23d5ce4900d1b7bb33b8cb4a600d3e2476b3be399000cffc3b6c11c93f300d1fd321739e2e8c00cdb125b68207a1b00cf4bb8c6756924400c964e2224e9713800c5739c9c8bab9bb00bd9b238f6410448⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨652,89846,0xcd2559c83f277e500cd2d77f6caa33b90000000000000000000c98f06afa45146500c9ccfb24325c50a0000000000000000000c184a51d68c953c00c505100fb203a6b00d509c46ad30524700cfa5a3cb402611700d371aeb25d5fc1f00cf1b127b61d572700d1c0949eebafaf200cd331cd00a4ac9d00cfc174970380b8400c9f63f958f159a500cd262ee57f0f66f00c58dea60717bc7e00c33a202e49c417500b9c50a9b4bd91df0000000000000000000cd265e34c3fd72800cd2e7ed87feac420000000000000000000c990c5c40e6fa2d00c9cecb9128229d10000000000000000000c18b1c34cbce52000c5069fb5e45d5b600d361df6acef19ac00cfa6e648b7b3b1e00d1ef38babd8eb2600cf1bf398753b67800d12dcb98fa75fd700cd34255e69260f200cf30be63e8d279c00c9f81b04547731700cb93fec341e090000c58fa7e01041ea100c1ae6399b238a3000b9c5a82c095c7c8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨693,92283,0xc95fe1f6e25413f000000000000000000000000000000000000c5f13bb573bf09b000000000000000000000000000000000000bf313dfc4d4174c00d14dae969eebdc800cd05d0adba3bb3e00cfc40a01f0d43b000cb561cb58d433c700cf0aae35a1ff6f100c967baa9ed2cc9900cd04327d3b1816a00c71901b892b03ab00c94920b83ed3dec00c163dcf1ac3654600bf55dc0c6a7f08500b593abded34e555000000000000000000000000000000000000c961affc0296766000000000000000000000000000000000000c5f42d89294ca31000000000000000000000000000000000000bf359354d8e454600cfbd2550c47d92f00cd0707f3622333b00cf2f5cbc280867300cb57bff347a989600cd676d95227ca4800c9698dc358cefa500cb613d4c027cc1600c71a8c3bc17485700c7c40683cca6e1f00c16645ae76b0e3800bdd6e5e19567ff500b594d0e7177e1fe⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,93896,0xcd08be64dfe248900c936c5cf0f6f8a900cb62082f12b679c00c78d761dbea911c00c9981577dbd313e00c592d44e9fce1b400c77ebb94cacf34500c31edc51b3ca46000c3b70e6a61729f900bbd463315f7f72800b9b11dc3acd9c4500b104edbf56e1fa1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨554,95863,0xc18232abb4b3a6900c19073d55b9465400c199d07fc6211f600bd987b6c94a5eb300bde99c20c03c69700bf0beaed0eab8e138b5143a8b11f92fe00b789fa55fad7b4100b90d7c3a6e3951a00c9c315e90f1793100c55c608fd4a378600c92416ebd44f24c00c3b01b455712da700c7416c32f6fd21000c1a03154d68e01900c5166d34376ce9900bf1a958df2c391a00c10971076422a6300b939da8711e4bf600b5fea5afca85bdc00ad58bd13e98584900c187f66b9c8709d00c19637954367c8600c19f943fadf482900bda1ec87bdc27ac00bdf30d3be958f9200bf10a37aa339d5f38b53ef1f7daf240b00b797777ee81d91e00b9143acee4dc40900cd12a1eaf06c3e400c56074327bfacfb00cb63a9c8f86cbe500c3b55c0d08ccf0900c9876177aeaf09000c1a5f514be6164d00c75306c8ecdd26000bf1f4e1b8751d9900c343371937f610d00b940991b8887ae400b936e527d2b104c00ad6836ac18aec19⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨779,97616,0xbd8d710b894136200bd9bcf71b81e9310000000000000000000b9afc985acec71a00bb0353acc04cdd60000000000000000000b18ca7daf9fef4a00b3e1525a4835fd700c5df164c598387c00c16f2ee1b1de45e00c530ab59eea394100bfbeeba7486e75600c3497c7b758fb3e00bda5d6a074be4a200c11dfe7c854042900bb205fe916b2f5000bd2f812d8c8e7af00b5679747ff79b4200b325929aaaebe0500a98ffd7af9df5670000000000000000000bd9a3e538e95cec00bda8beda26617f40000000000000000000b9c4ce67ba731bc00bb0e3701b04666b0000000000000000038b30a47fa1213fc900b504d77e530c3b500c923ae3763cf90200c1786a468b2617b00c772fb25698c3e600bfcae27fa05e43f00c591330b748e12e00bdb2dd48f1bc69e00c35c3db82f60d7000bb2b80b9b2d43fb00bf7190132e7e1dd00b57d0b12fc3d4ed00b565781b44cf67000a9e05b959740f11⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨913,98332,0xb9a3bda5872e1e5000000000000000000000000000000000000b5f84b58491489a000000000000000000000000000000000000af33110ca62d6bb00c1ee44a8bea633900bd79a34199445bb00c1388445e20a24100bbc97006c60e30400bf51666e0b80ce800b9afb5d892ae3bd00bd27ba6158c01ba00b726502f31dca1f00b9473a405a4cd4300b14bdfcfd28ce9100af409832cb85b6b00a572560fd16c9e6000000000000000000000000000000000000b9ba0099c5854b3000000000000000000000000000000000000b70f44e3e70e0da000000000000000000000000000000000000af98b74cbb5cf3200c52cec552c7278300bd894af9e51ffd200c37c894ff7d4c9400bbddea8d4ee364200c19ad5f14f11bf700b9c639fd5f9697d00bf6817fa38c92bb00b73a3dd60817afa00bb8e72f60bf43cf00b17589d9777024300b1865f5319c1b9100a5ddbc29df3bd4c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1145,98542,0xc13410dee226d6b00b99a30e49303b5100bf84acef8bc79fd00b7f25ac5056ec0900bda1d3941876e5400b5d8308c91c8db100bb68fb90b8f428700b339a785966b09600b77b8bc50f6adf900ad3549c73735e4900ad669a82c66231300a18f0061e41f863⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨689,118571,0xb3a01383d3bafbd00b3b14c889ec4ee300b3bc9c4045918d400af7177fbe70f46600afb94f68a45523500afe23e97782d44138a5da668434cea4800a947df8947cf6e900a9c1b9974f1da0500bdfafa7d67069bd00b9271f1a8cc1a6a00bd098d44fd5752700b726fba30edcf5700b9d4f25b5d03e0b00b3c451157c15dd200b74a3ba8f4ba9a700affc384e2e2935600b312b12596bf55200ab06264e5cafbb800a7e708291f8de8b009dda91dc81c9277⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,116253,0xaf9fab0c97bfc4300afafdc34304b1930000000000000000000ab8b60cb913f47500abd8ec19db249cf0000000000000000000a33ee26c24c002600a585af4b78de92400b9d9761b1edd3bc00b511817a8694ae100b7fa22bd16b5df900b31785f2c76ca6b00b5cbe791b91282000afbb2e1c031b57800b354969bab9a4b900ad0661861255ad800af3f9575027037d00a7267cb5c149c2100a50408652e7e7d9009b044b120647f93⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,114678,0xabb5a83b5628c56000000000000000000000000000000000000a7ce9795955348a0000000000000000000000000000000000009fdb164a5a7a6da00b5cd66e04fa6a6e00b10a328aaae468e00b3f4f3213ba0a2600af14f97ea6ac00b00b1d175107a0952800abc2a35bec68b6a00af627db9948113a00a90d308424975e000ab58f024cc461be00a307b04435aac4200a116172aad9aab60095d1284c1ea2e10⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨365,113922,0xb1d3b80ce46df6600ad0c7ba12ccab9000affeceaae65805a00ab18f9ba5011c1700addc2c9ebf997ee00a7c8c97fea15f9c00ab65d689e7a73ed00a50115fbef6a8b800a745fd318135954009d5ec21eeda0875009bf8f7c26027ba4009138309eb6cf2a0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,114700,0xa39c584208540d800a3ac82370f089a200a3b71fe82ebab3d009f68eb88ba3ca31009fb1a08bfafde66009fdb0dfccd2ee2b38958b0d53e5046b1009922ffc10c684f000998f9428f83b1c900ade10f835b83e6500a910f44a66430e800ad03dcc6f7f44b700a7199c5ebd3113900a9d9a589e6439a100a3be5b73c66485700a7533a4a18031ea009ff557d1e3f531700a30e0ba22b1b2e00099d207cab43bdbb00979eb7f117cbccb008d975d42667cc55⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨269,115755,0x9f9d912315acb49009fad44cb652cb7b00000000000000000009b784a733c75d51009bc5ba1f689853b0000000000000000000931dd62a8c6fe3d00955e22d9b8978a400a9e4f80d09e388700a50ff6da84b745900a903df09ae3731d00a31688d9722245300a5d80f2fc1bc9cd009fb83ca8fc328eb00a3584fae1be66a6009bf987a7a954747009f33441b379f22a009707c00087a48e60093e58c00838c97c0089d114783286aa7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨292,116043,0x9baebfadb18819300000000000000000000000000000000000097b2f799a123b110000000000000000000000000000000000008fb26c0e390f89d00a5e809cf2f77c2f00a10fa5c5116fea100a5055b452d20336009f167effc2a02b300a1dd16983a954c7009bbb807a63b2a55009f615ce2bfa15b80097fdb49fd5e1740009b495b5f42d86650091ddf394349de7a0091084985925bedd0085a9a0c18c16f10⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨317,116186,0xa1f08778ee0d0af009d1251e7e6b3c6700a10988261b23adb009b18d657746b9bb009de33b28a1c63320097bc6a7e81341e5009b60bdd38380edb0093e2a04e3e75df0009737899ceef3a1f008d44829ebc3eb84008be8a485ab07317008125deb136abc62⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨262,117228,0x938e5f1a41da33700939e18fdea94bc60093a86d14af3613b008f5574aba4eb348008f99b3bbfc01012008fc0968214cdd2338857fa62228ffad8008911dd853e2ece100897651db7d678a1009dfae720b21ce37009914e7caed1aac9009d0bc9a26248f1f0097173216681af9e0099dc837482b4e8d0093af767b1b2905d00974ce9129dc4319008fd943735c9320b00930436d60daf8f60089b3cc7837425a900879e34a73d19a6a007d921871369ac19⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨209,118160,0x8f8fae2b7d8557f008f9ee45a6fc046700000000000000000008b66eb3dddc3834008bafd1ab80624b30000000000000000038831b5054e29754f00854e8d98db44fa40099fa4c854122616009511eac0283e5f5009909cec91899908009312cdcc4e52b830095d8fff25b646ef008fa984db7c1a296009352772865d41eb008be09477a60b470008f2a1ef84cc246e0085f3850357017b80083ef607a737b9960079d15f7583d5e58⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨238,118176,0x8ba1e0329df56a500000000000000000000000000000000000087a233c4c46a14a0000000000000000000000000000000000007fb1d84d7ebee900095fa76d68dc5ae90091109fc7b66287a00950a6f00e4f187a008f1299c051102830091de1be842073e6008bae372541b5913008f5ce1558031a940087e8ccd5c88ebda008b424c612e728ab0081cd443032c551300810f5cb46ebda7d0075af9f2eb157686⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118051,0x9301136cd434d51008d135168c1ae34900910ec0e2fdb0ac4008b15a58485c1968008de5d04b10228690087b1bed0199c87c008b5ea37550fcf220083d42de780275650087349e666cd4a14007d451082504594e007be91ea58d6734400712d17fd828cb44⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118628,0x83835da9ad6d1090083920f59ad5552400839bddb61ffb559007f4cf0d968ac0a0007f8ccb837978a29007fb0e49ee74cfb5007515e145712867d007900c252355ea7200795e981b15b9649008f011894fc135a4008912552d3cfdcad008d0c26816bec55f0087111198982a8550089d7f1864a17d6c0083a25c26b439959008746a88b7f3d4d4007fc794350ef94eb0081fcbccb408669a00799a1bcff492f570075c1f9471b5653500673142629262ae5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119199,0x7f74da8261d10e7007f8334c27ac4eac00000000000000000007b44ed4f8328462007b89d4b1d6e859900000000000000000006fa9a4d050193b9007500c9c45517f2d0089eb91eb565fe710085055fa69f7d6780087fe9934660c9b300830355f6fdb56cb0085c163b7f406540007f8d1a4d09de3f800833cf7d424eaa20007bb72d5873367c8007f0df194bda6f5e00759c56c328eab2d006d06a63e6bcd1b8005da47acb7be8d89⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119181,0x7b705934fba984e000000000000000000000000000000000000775866bc390c7e30000000000000000000000000000000000006ba38dbfa9b23fb0085d3e3d2cd07d8b007ff19509deff3580083e681d6f2df9a6007dee9fb8498f75e0081ada0048eb5af2007b7ba3f9d8b3510007f30cfe9227349b00779a3af9e5f0be1007b05aa5a78af6c700712aadf2e44b0780061c0bbecf848f8f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119389,0x81bcded2e15bba3007bd8beb5b8eecc1007fcce6db94ce2f30079d3756c97e5855007d9289eb276037000775f86b7bbf5ee6007b1388b8b09ecd700735443cb73390c00075a08cd44d43a7b0067e79907ff36fd50000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121076,0x73091cfda3125ef0073195dc2f1eddea007322919a77da2d6006d41d4b28b52a1f006db5c382f0d3320006deed6f2b6fa572005f2d3f829422d8200637061937a0b4180063f84dd1ce354ee007d9d74ac26eb7400077b4b0c2adee606007ba38c6856039870075a42f23a77e7dc00795e119dd286dd1007328d6d385e0d060075b1c39c59c331e006f0972dffb1bc11006fc85052d45291e006524549159ef82a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123678,0x6db2a58b3c8bad3006dccd2dfd4fad07000000000000000000067d19aae3128017006951914a4d5ffcb000000000000000000059c5d35e7906647005f7bdcf6be393b500796a54c116a9e1c00737b22e537894e3007766f14cfa7d40e007162da2a0e70feb007521d856cc47759006dde2506827855b00715c8c0c4b82379006992098ad15c11c006b877304b5de9fb00612d712176652a60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125936,0x6962de7112d548d000000000000000000000000000000000000639291ec3727bec00000000000000000000000000000000000055d3f88928496bd00752de77cb9655a3006f39613f467b11200732549d1c3b9656006d1eef754d67eed006fcdd68adfe1c530069750004970e535006d0f28be9609f2d00652178e94a32c5400674318fe11578e0005bc61e1f2c8deb50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127930,0x6fe2cd04bc28da40069f1a30db54deff006dccaee3afbe8510067be2e75b025f90006b60fdd17886d1400651610d1c78ff1100678cd86f9c63ade005f6752d903182f70061cf60d3b1bad9f005317b96525386b90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 333053707999855521464819575212042978479678270480284132605372

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,28⟩
def factors := Factors.ofNum 4294 5322 4478

private def p28 : Recipe := ⟨0,65537,0xcfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨52,65538,0xd71753afc26844a00d71810f465a4da300d7188d42b41e76800d75505087a65ac600d75aedb39e0019d00d75e4b99798a25d00d728ed877761ac200d75897edfb9d46200d77276cbd6e088e00d954f7e120dc0b800d54a6aca785124600d9c09cd77c5591e00d5b242d85f8fcb200db2474fd0df056f00d718e1f307250c200db773679e8911c500d7606e876c89a7200dbcbb9a002361ce00d7824c0bb5ca97a00dbb0bf649f06a9a00d162c5bdb02c89c00d714ad12aa9a44500d7156a574dd6d9e00d715e6a59c5076300d7518c98008d1ed00d757754324278c400d75ad328ffb198400d7247b6cfca5a2f00d75425d380e13d000d76e04b15c247fb00d5e3a5ace0fc2e800d5476ed6931591300d73e3e74ef6a7ed00d5ae441f2bce85c00d79ef4cf75de7fe00d7163b55ef570bd00d90a01268a37aa700d75cf616f2b119800d943cabd78dac1600d77dd9f13b0e8e900d91bf2351d08ab300d136dae25ede890⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨81,65538,0xd74c13323a3097200d74dc2a64cbb0290000000000000000000d716f153df5ca8b00d71ec355beb82180000000000000000000d3703b5faa099ec00d3f87c41204f8b400db5e0a79bfe2def00d740064979a426800db750feb68c17ce00d752797713310f300db7c5fdfc60e26600d74ee9636ba0cee00db650a51575ec5f00d723c798a5f965200db0a8421b723af100d52b5116411fc1a00d5b650088168f2a00cf0162c17e9caf20000000000000000000d74454854298f7300d746000cfcd29440000000000000000000d70e58da8199f2f00d716190de030d0f0000000000000000000d34b4b1a7488b0d00d3d22d6dc91ffdc00d7f6be33b1d304f00d739cdcdc2ed9ed00d90c539fc7b7cb400d74b7e416987adb00d91211f687f8a4c00d747241ddad252600d901f289ddb5bd700d71b12041dd5a6a00d780a4b6ec49e4c00d517be671e4f90700d32e5d14f63141200cd14a45aec8627b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨59,70176,0xd5b102914d7bef3000000000000000000000000000000000000d517663a0b91527000000000000000000000000000000000000d1407b09a68e3e900db5c04df152162600d72f70c8efbfc6300db3d3ffd40d0a8800d7102a68dce477c00db0c51abf14f33200d5b3f5eeebb394800d991ca3ac5e9e5d00d5214d4f6d2c3aa00d7c3f9299af193500d1b00dcd554c96900d328552927896b300c9b4a72f598b1c2000000000000000000000000000000000000d59988b7b76bc5b000000000000000000000000000000000000d500a35c097e4b2000000000000000000000000000000000000cfefe596f524ae800d7f89f6300ed4f300d724061a86e442400d7cd74ef5c8279e00d70471516230b7400d7876e5eb60cb9c00d59c6baf8afa87400d7264537b65180400d50a4c1405865ac00d54b3c0f72704d500d1634480714eb2300cf9ce9483fdfc9b00c9040de9f594f26⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨192,77719,0xd73cf00c171a63500d554b722d8e516000d705bc6d15e651a00d50e8d4a381331c00d589d7cea70fe4200d37075e7570745700d501f01a74d937d00d18a0bb1ecdc63a00d1e5365f2cc7fa900cd794c609b3460700cb943ddee61b52900c3f2f54d9568f8f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨347,83418,0xd1045bcfd827a0800d10ae0b90bcca2e00d10f28d0d8e705f00cd986e19d43056000cdd0268d1225e1b00cdefe63d7acd7f400c5f95d967af385800c95298af27927d900c9c7644ce4df26b00d7772a6f65ad32300d332606cc20b93800d71aa1c30ed5a2600d1c07d183f17bb300d57a982511705d100d11213939ccdd7300d3a8757479fbfe700cf0205e3ddec9e400d13b4fbc9845f4400cb076f8ea191e0800c94ca9a1c0e0cd800c1061eb40314e8d00d102e6c652a58a300d1096baf864a8c800d10db3c75364ef800cd9545442674d1300cdccfdb7646a5cd00cdecbd67cd11fa500c5df565854a662300c94e48c0598368c00c9c3145e16d011e00d5134f538141d2400d330e734a84651400d3a0f169c0b563800d1be4b3b888698c00d318706436f2d6300d1109e8a174bc0d00d13cd006de01a3b00cf007179070edbd00cddcd5f2894418100cb0547973a8a56300c5db904118dcaac00bffb7e04ff88782⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87374,0xcd676cca1dd7e5b00cd6feec750a2e860000000000000000000cb1810397331e8f00cb3b0530eae4a7a0000000000000000000c3a30515bfcee0500c5bce4f94fb115700d52126693a4052800cfcfcb88c22e75f00d39fd0a6efd4be100cf4361c9a3b89d400d308f848dab2b1d00cd75d693ea2666b00d11d93c1101b56600cb523945363532a00cda897140ebe0d300c740400cafff93b00c588bcf8c6467b000bd3c29d6a0f7dda0000000000000000000cd62dcd383fc68900cd6b563057424bc0000000000000000000cb12fc68aee626500cb35d0f408a39710000000000000000000c37c31747f9869200c5ac8a685470b5b00d1a9c0db6835c7500cfcb0a84b50239f00d133c546007dc2000cf3fe0ee9a053af00cf89b48e4628cf000cd71381c6404cfe00cdaafb732dd511200cb4cf0755f0e1e000cb4001b2a6bef7100c737aab73d14ca900c32921f3b7c090100bd128cdb668a95a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨470,89618,0xc9e1b4a8301b0ae000000000000000000000000000000000000c77fa964e2fa4a5000000000000000000000000000000000000c160f60e742a69000d195b9b55e1e1b000cd422d9f3abdc7500d11c99011cfd6c100cbb5ee2571be6f100cf60ef0cef7853d00c9eabf7f686b28e00cd711aaefae0aa500c7a701b71ee767f00cb055db34f9761a00c349046a4d2a68100c1cfa7dcb84928a00b945b8fa46b7dc2000000000000000000000000000000000000c9d6e14ad7643da000000000000000000000000000000000000c7737c6ad95fb17000000000000000000000000000000000000c139d5c66ed30b400cf2b39155d78c5f00cd3c98a4469dd6400cda610f38ef81a300cbadab3d6cba60f00cd06a63d47b412000c9dfd64e1e6cfdd00cb14617c0b9cdf800c79a7b55cab2fc500c78aa2ba5a281e100c33559b532836c700bf5bbde0239ccf100b90d2f192b0d42f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨470,91298,0xcb8d8e6a308940f00c99cffd1eba8ef700cb12f6f30323c7300c911aa44eac08b800c94cb4f67ac10d400c725876ea699c5100c74e5cb20b06e8100c3cb787cbdf43ad00c3b1a2ffc4fe81800bdf180b491c104300bb794d9fbc6ed0600b3a7fec896461b1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93341,0xc33973b0b53e18e00c343d6b85910ef100c34aa9184875e8000bf773a97def4f4700bfb8336d3d79da800bfdd38969bc82ff6cb779f59c1b99fb200b9c9962f688b1a900bb31cbcbf424b8f00cb476015b022a7000c5ff2cdb390c44200c9b53ef2e29b51000c548572d404250a00c7f759465cbd09d00c34f4ee365f117400c5d292bd6069ab400bff4b67489c352c00c30157db502aedb00bb60ec22bae00ee00b98a70def83683200b13336bdf8fffc200c33f1a54e914a0e00c3497d5c8ce777000c3504fbc7c4c70100bf81127e0369ce900bfc20b5361eeb4b00bfe7107cc03d0a26cb7b0c5f75f3268600b9db1583361ab2b00bb3a8b75daec85000cd56a420b30944a00c7036a8ef3e8b4f00cbc9a292560c6ee00c54d5785dec9fb600cb0769000a580d400c354f58799c79f500c7e85475151898d00bffe8e5aae382ce00c50d57e41a37ee300bb69abcca1a7daf00bb9cd5825de98dd00b14a4899466f6b8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,95010,0xbf661c0e33c55aa00bf715213325ce3c0000000000000000000bbc12ec4df818fa00bd054d9759d65da0000000000000000000b53110ab81ca04500b733d9e24546b1c00c77f75a77cf1a0900c3292f299077cbb00c5f77ff39f6e0d400c17733bc8b5664d00c51d8dab356a0e900bf7921ee8a7460700c30a45a37badb5d00bd1dca241b6732700bf43f92f3685d7300b7b5dc71a58fd3400b702978a71e6e7600ad80f35b6b485850000000000000000000bf74286bbb8e1cf00bf7f7fe4d1230810000000000000000000bbda9e4afe2dc0300bd126a5d2a073070000000000000000000b578dd5a59a570100b7520657d8152b600c9915733fc5525000c332983e54b166d00c9077d3d85d69f900c183b179d6d167d00c72ade766137b0c00bf87668ad16d5ac00c516b042cb421f700bd2b2702f53922500c153149dda20b4f00b7d5af19922166b00b90ea67b76969bb00adde84335428eb8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95522,0xbba4741bb98cafd000000000000000000000000000000000000b921a5e82ffae67000000000000000000000000000000000000b1fd7190e8b82cc00c3b5f27d9a5099400bf52a4debdb738600c31e86b2aa9d7c200bdaaa05e4da1f6300c14576d9fdad43800bbae8c8c6b7594700bf331bb3f8d066c00b9476e50ce1a06f00bb815c063bc687700b3cab7c59f8b5ba00b335f5c80c0ffe600a997293f2fe6c65000000000000000000000000000000000000bbbff7edf931783000000000000000000000000000000000000b93bd990035beee000000000000000000000000000000000000b34260013a7a9ff00c5ca5e7c55b2bb500bf64412861be83a00c52be31a9f7233f00bdc270f1655892500c354a414c7f187e00bbca5651b73bdc500c1416dcead3a9e800b962901f84f2efb00bd935440c63019700b50756c4746d43000b54469ee101ffd500ab108c5ce8ff42d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨823,95555,0xc305182ba13036400bb9fccbe957d60e00c1557e3c9181ec000bb07806760c246200bf831ca9cbe002800b90c5de3bc7f77b00bd6932e63c9512800b5949b9d894f35200b9b1be2c92c7db400b107df7f1388fba00b154f5d1cc5dfe900a7120e6cde60b05⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨469,101090,0xb54e67e38b2a21600b55958d9b147a3100b5608871180732f00b18e32faef0655800b1cd140e32ca39b00b1f0e7f307794eb6ca9f57b40dcd396300ad05caf3ce666ce00ad5b6cd540c50be00bdd0dae6d67bcd300b93ac5f5eb0f78d00bd1f3bd8b7ae62e00b77679efb6b2f8300bb33919e541d94500b5656dbe3a8e70400b90ea5382b65b4c00b303d20d597d50d00b531e3d7192478c00ad8fd534d848fe400ad1c49e8312bc1200a385534801392df⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,101872,0xb1924307224f97d00b19e2b3d4a723350000000000000000000adfbbc17efeff0a00af22cd4650e889e0000000000000000000a77d89f56dcd2bf00a960a97d5cd71f900bb16772f39ae94500b573ae35d876b2200b9562ba439354cd00b3b86c647c19fe300b76efa21bde306800b1a676dfcf3044100b54a0ceacf46b1f00af3b6430d40146b00b19457fd0873f1500a9f2a11c02852d400a96652bb688ec11009fd6ffa2ec00530⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,101876,0xadf34d829a70dce000000000000000000000000000000000000ab54145362d0731000000000000000000000000000000000000a53634eca23bf8b00b74f05f1ab0e10f00b1bbf43b9ada2aa00b59c5ecf4e9efd500b107e3910d156e300b3bcf361b6c0ece00adfe5ed010e9c4f00b194086c1b2c7ec00ab7b82f373147ed00adf2112f7a0f7b600a7086a00d9a408e00a5a43c698c8f1be009bf7c8587ea2aad⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,102076,0xb399a0e895305a500af0ce10a9d8f27c00b1f6b58c03d8b9c00ad3e7cd4e44a46d00b10d5e1febc80ae00ab309c4964c273900addef55a1dedda300a7ae6b20fbd50ef00ab157c7a3f3808d00a1f073df344d4a600a1c3f88dd7dcd310097dc81aaed7e257⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,103264,0xa749e26341f2bf200a754a9cd7b719d400a75bbe1b834031c00a379f2474a2d66100a3b6cf6c59f7b9e00a3d97d58d2f5a826c9bae13755fd425e009dd68af740c7747009f381c93ce3a6b600aff66fc5ac148c500ab44c7fe307828a00af2fd1f4c79def900a97a18ec0f2036400ad3e158243f23f700a76090d18faa0dd00ab10476e1d2e40c00a3ef7ef581f744600a725c85cd19ab54009f6723736d15a62009f00bd351351e840095522d831927839⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,104248,0xa3893a50c71616800a394f7e910521fb00000000000000000009fddbca570844a000a11251a38a5b2dd0000000000000000000995edad278dbd6e009b41e0ffda47f2200ad2b998f9a038c500a77effef3d1ee3200ab67866c5de3ec700a5baeb259ce029d00a977b2d84d076db00a39d25d0a300cb600a747c1b1911728300a129ee05ac9edcc00a38249b75d06e0c009bc4ed3bd5f54ac009b53e8add5148680091ac7f75326eb0e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,104372,0x9fe46506bec9f690000000000000000000000000000000000009d3fd3e2d4696810000000000000000000000000000000000009721ce9d0f4d33100a965d782f23b62300a3c647b64ff54ba00a7adb782174fb5600a3074895936f08900a5c39772b3bc90a009fef40f69967bde00a38ea4c246db000009d656e6a19c2e4d009fdd657434dfdb40097e81d5307642e500979800fd242a104008dd8f54ec88fed8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104511,0xa5b198a6b35eaab00a110f2f71cc925e00a503d713c4f1938009f3ba98537aec7e00a30fcd71d55da40009d268f0e9ca332e009fd7f1c7213814f009996b9d10222f44009d0c2b90f589eb40093d3d0ac1b518fa0093bbdb691625b5a0089a5706d5b2aad1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105214,0x99427365f3287d700994c6dfb038690500995316c7c2620570095742c97b2c4dee0095aba595bf583e60095cb01b30c61fac008da1e822cc57d0e008fde7d58eca14b9009132c418b1b044a00a30450877007546009d46d85730d88e400a1351382aa65e7f009b7589505d10bca009f3e393483fac040099577fc08b30aad009d0c8d8214c41e50095deb6faa12369400992132104df3e0100915d974be1f661e008fcf5204d6e12cf0087336aec34ee9db⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105503,0x9574280e297fbdb00957f3b3cf2164a2000000000000000000091bf668ea81a8f2009300cae497a1135000000000000000000089f1e9d0e890033008d1e8751a346e4f009f28853b44af0810099734807a9e2346009d5f1ef10f1039a0097a7b398229bbf5009b6a7214462d433009586d4ecb6e410e0099386dad3a641c10093167a22324752700956ad932d2aa98e008d98537a553ac31008b8fcaeadef3efd007dfe38bfa703ef8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105303,0x91a8dbd7078a4d00000000000000000000000000000000000008f0c11c83892cd4000000000000000000000000000000000000870e51b3339a998009b48519bdce239000959af10a36898ff009985b450b1729050093d6834206921a5009793c18dace8fba0091b2d29ccf1ea7800955ce9bd7317d7b008f2eed61df5e7a900918c1cc77928f2500895a089c3199d3a00837077c841c26a800773a9dc24941dcd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105578,0x976a9634c0f99d10091c54f1fcf99c2a0095abeb996acb1190091016e95d5ebcf00093b472e920e7322008dcfacf91c1478a0091690ae9c4407ac008b23d588b0ebd77008d65019882f05f900833ce4d6cc7c328007b23e88861add1e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107398,0x89958ced6c7cd690089aafd21fbcf5630089b7209288c936600854d220903c9dd40085b09097b93dadf0085e184593b88c64007987913cf89f1bd007dded3f9eb07903007f47c05c1bf94e6009383dd5bb28f96a008de16ca7de6763d0091bed67c0e020ff008d092eaa4daeaa7008fb25139514e4140089bf65eb327a94e008d46b88a6750f5500870038a773b94220087f240a53168996007f7bf9d4d17a2ee0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109991,0x857b1df534ad46d00858dd6d2a51bfa20000000000000000000812d83edff7fe6c00818c2508f620d2d00000000000000000007526f1f34c0aeec0079edc0a4579cf4a008f82f0caec10f130089db68a2fb6676d008db227ebb42e6f60087fc6fa15c04012008b982773766236100859a41871b04ab500892bce6ef59c5760081c674840c8bd820083f294adcf387f6007b87d1bc64bec860000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111854,0x81642b6342489e10000000000000000000000000000000000007d376ea05492faf000000000000000000000000000000000000713023608c20bee008b6e153613a3a630085be87f0daae946008993dd31b17ec7c0083d51a299cad593008774f3b76c8178300817259d5ade243600850f7be475780e1007d8be830cd89c3c007fd6ed9c518e0a80077272288667eed30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113113,0x874f25463ad0596008196ce705d8726e00856d2c7e248425c007fa56ac815bd08900834b1cf202c7393007d43c458ae9b645007fd1e77399494cd007933a8be3c7c8fb007b733085a191012006d6b971910f9c390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1188000207002570726251711896610666443463488881128623943572369599

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

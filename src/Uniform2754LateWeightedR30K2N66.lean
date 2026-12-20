import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,30⟩
def factors := Factors.ofNum 4265 5142 4425

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨48,65538,0xd5d43d6f7aee9f6000000000000000000000000000000000000d731277c3bc9e13000000000000000000000000000000000000d764a309ae15c1400d910473d76a78d000d5089733813f4c300d96b6eed0b2d58500d56150e224f950b00d9e49db56a3722c00d5d4bf255824c2900db424b5a339ed8f00d732ca53d167b5500dba4f607430981100d770c30ada2f51700dbc2f07d3e799da00d30660f487c2481000000000000000000000000000000000000d7212d9fa17a1a6000000000000000000000000000000000000d778ad11b611329000000000000000000000000000000000000d7b7098272f0ccd00d574eac8794507b00d54702071e85e5500d5f1b889f48617700d5b48fb4e898dbd00d74bb2c870e8f7700d7217f0a78c405900d7b89ab33d9f39400d77abadf198434c00d91dda3ece4bc8e00d7c6422febad64300d91ec203b42664a00d31a6837e85633a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨139,65538,0xd79f28ea134bec000d7568954d942fe400d7c40903b8570fa00d77210025dcfcfa00d7d9827afa63d5600d778b43dc76a33a00d7cd28047c05c9500d755f7baf30600800d76c64cffd20d9300d57ecdefd65564500d38a95d9a58dfc700cfa97147344c2d5⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68892,0xd5f560a4ca6a2ba00d5fc0ae4969b17200d70035c119d6c2500d5339f1e35afcd400d54bccbb5453a6700d559937d3deaf3000cf8cebc1f51a19400d1a0cad1245fbd100d30ba562d93a54300db894b2c52e6b1d00d75866f6171f27200db6c5a16b383cca00d73a532dc342ec700db3a5a8cdc7ee2b00d701b37cffd348000d9e2d1e8f3beb9900d56251716bebf2000d91b9ca662d6dbf00d32fe8508f1e0eb00d39917ca6ee42b000c9ad865c1d58d9400d5f1fe2534ea22900d5f8a865011b0e200d5fd09029e2d7ba00d5310ada766136300d549387795050f600d556ff397e9c5bf00cf80c2def6ef89200d19ab65fa54a75000d3089b2a19afb0300d91334d4d7180ac00d7564878dde434f00d7ff64ee8679b3000d7385cd200a5b8e00d7ba66c762f7cb100d700023d351343800d754ff6bd8e6bb400d55fbd2dac9d5ae00d590e11c0d37d1f00d32cde17cf936ab00d10b2c46c971c4300c99290343918b6f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨630,75997,0xd3f907ca46d715200d5000ca9005e9200000000000000000000d30dbf0c45f0aa600d32224462ed1ea40000000000000000000cd22eff1061e29d00cf169fb25e8e54f00db04667bb6c208000d5b886e656e0d0600d9b312123abb25d00d568b036dc19c3c00d94d39b9b4e570b00d5027c36dfd115400d7bf4a985e98ae700d32f86e5b92df2a00d5b74e1df102ccb00cf80c236b85ae3b00cf1fb884a0efe3000c702804d371a2080000000000000000000d3f136c769fbc4700d3f83e4a502c3150000000000000000000d3082ebafefcdef00d31c797d63519f70000000000000000000cd0bb2b07bc950400cf0a115d7d9d0c300d76eddd5ac8c60900d5b2c7d71184d1000d733a021f88080c00d563c0d0cc422b400d5d88fbebf4e9c000d3fd1692a8ced2500d53e81108f9b2a600d329cb516d8539c00d3399f4ba14453200cf73a12e30ba00c00cb8c42f2aa2dfd000c59e12ddbb23cac⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨493,81159,0xd1aab16c92e98f9000000000000000000000000000000000000cf9ea33e03ba703000000000000000000000000000000000000c9ebdda085a12de00d908c3e4dc7aff900d3b536aa8675b4f00d79cc9d46fee02200d34c98b1c908afc00d72298d636de08200d1b0134aa989ff700d55f1b1bbe02ab500cfbb00df5ee533500d32744df8c30ad800cba79744838791f00cb60662d0ed25fe00c307382d2b27daf000000000000000000000000000000000000d19e7fe088ff093000000000000000000000000000000000000cf8e4a8abeb7103000000000000000000000000000000000000c9b0b03adc57e7c00d576b1d1c0334bb00d3ab79187e3f2ea00d52561435e6558f00d3448909148321000d39e7029414f1bd00d1a3cffde90779500d1f76da7cf56a6800cfaa4cb5eee8afc00cfa97c5ec507d5200cb86c15f0ba4c0e00c7ea3c41fc4aba500c1a092bc599cdf9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨418,85369,0xd34046b0e31648900d1607709f32ee4800d1dba75161c538c00cff7c296e2adfe600d139b23bfb96be900cf2a7ca9cb16d1c00cf5bffd9cb5bf0800cd08cafc515da5900cbfda130d34e0a300c75a9f3b5b7bfbe00c51bd2d412e00f300bd6886eec4e69d2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨286,89154,0xcb6546185538b5e00cb6fd609b8d2c9e00cb76c5e90cc436d00c7d9a04c05d8d3900c91241a6462818700c92797565408b1582c11e6673c5aea9000c34a8516846009900c3b5d1b51366fa000d340e5f8fe065df00cdfe907aace5f3c00d1c21ad45c902a600cd59c935d606f6100d11356352f655f200cb7b7fcce0db64a00cf1295c0f12245f00c9352120de72aba00cb51912cfa5dfd000c3f77cbb224b0fd00c33c1d1f6b1f7ae00bb0cc4d6fc922ae00cb6627f7318516800cb70b7e8951f2a700cb77a7c7e91097700c7db49a922fc02200c9131654d4b9afb00c9286c04e29a48882c1239399456f93100c34c3b422b1597200c3b787e0ba1c87800d19aab2e8428e1a00cdffa2dad7e8a5e00d121bdd96032ed800cd5a857add2ab1800cf6446d9e317bf700cb7c61abbd27c5300cd66d69995de60600c935f5cf6d0442e00c9c2deb96defc3c00c3f932e6c9009d400c1a2256b84d590c00bb0f67b5a8cc7b4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨396,91914,0xc7bab8f94f45caa00c7c7038d4f895c40000000000000000000c530a8038b60aa700c55c9e87cb89b720000000000000000000bdee71eed9b250800bfd0000ad95a21000cfa6891545dc7e300cb4c02ac8c298b200cf1f927fbf9940800c9b3ff1184ec87a00cd55aa4c1a9166900c7cf909419cc47700cb519499abe8c3300c579e389c21776500c7bfdcc05453e9600c143af48fdb016000bfc2a62a0f4dc3300b76f1f39f0068680000000000000000000c7bc934a1f9822a00c7c8e317461928a0000000000000000000c531e2d720149c100c55dea6861ec4810000000000000000000bde951f8122384900bfd0c7564418e8b00cf0ef3a2ad1c12f00cb4d67535d7208100cd730f1ff04d74c00c9b5cd6d12e015700cbbac6ec56a7e5e00c7d173ad0e089b300c9b8d3b80435b8900c57b3a3c38e602d00c727f2f8d4c0da600c1443c3b6161d4500bf2c4a1d4be5c7b00b75487ebed2c1c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,93062,0xc51673d7a33fefd000000000000000000000000000000000000c19e5f4db744183000000000000000000000000000000000000bbac1bdcb8c022f00cd0854672a7665200c79d4a25642bcd700cb640a15f288bf600c70cc92bdf03e3100c9a43528078d1a000c51c61a0178da8a00c7a03e1c4f3036600c1cd6f2db1c746d00c5185cebd9df6f200bd67a619731202900bd1c4ca3ee1831d00b3a81e613b86565000000000000000000000000000000000000c51dae78da0a909000000000000000000000000000000000000c1aadf61f78033d000000000000000000000000000000000000bbc09ca6768fadc00cf2a14ae16b263400c7a75aa6718a69900cd91801f9ff095500c7134dc3bd680b700cbd9dcb19403ee700c523a107688c6d600c9d5640a8c8cae400c1da0b83f58f01300c73c2949374126d00bd738b2893aa33d00bf4099ad1c8ee8b00b39b64b02bbabcd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨958,93472,0xcb6ed24cdd76d0d00c50987f4e8ecdb900c9ebc12dfe6e4e400c35828cdc36639500c92025cf525aa6a00c16a41b3871373200c718e3c1397c30500bf1dc79a33d4beb00c369541eec79d3200b98d20fa8688ea600bb6c4e0b988007700afff3bda057c6a1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨597,99000,0xbdd2e9ec37491bf00bde162bb35fb4ce00bdeae3f18f9953000bb24fea7c77dec600bb50cf2c0e2c47200bb69c630b67cdae00b3a1461ef90df0900b5a58bdc7ab806b00b712c6bba831f7600c72c30fdd81e50a00c19cf0b733d251e00c57b8c99d80d8ad00bff785f304ac5a800c3a25352602f23b00bdf15dacc29a90900c17d95ca644e7cb00bb799db385aad2500bdc788cd3b0471900b739f25e546349400b5e9d7fb2e6e2c900ad80c8d29364338⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100116,0xbb26c871a81f23000bb2ef12cff7f2670000000000000000000b788fadfad099c800b7bdb273ed8bdc30000000000000000000b14cc92ce03d0bd00b32a91453b142b300c37e03eed8d10fd00bf01c8553f67bfb00c1de8d6fc36f12000bd37f99d59d3e2200c107313044b8df800bb349f3cd6b8a9d00bde92bf93e2f3e300b7e0c155340773c00bb3bbb60f6a2d4900b39a836a0f1fdcf00b34d4efdddea39c00a9d97074e902590⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨381,100278,0xb77fa96825e2337000000000000000000000000000000000000b5134819fd84e68000000000000000000000000000000000000af1c94f6402c51500bfe47fc016a636800bb442d6405a957200bf2f89daeeb712200b989090babb9a1e00bd4f756cb81d52a00b7878c12e69778100bb3a7ac09cb8c2300b53033aad6529bf00b7982a347a6b36e00afd113f0ac53fad00af9ee6715908e2b00a70d54bc4dc597e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100537,0xbd37c634c64639800b79cf5c587a11a100bb854ef0115945800b5f2ac932177b5a00b9ab50932ea855b00b3eba3954e412c900b788de35ba83ae900b16d452f824b99700b3e26650745f66400abd844dd904ffed00abde826a5d607a400a3123716cbcc905⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,101689,0xb119b021368c14200b12262f78c8793700b128197d70af1c100ad56ba074b1741e00ad8a60cef5efec800ada7cef7d2d3c3d82a5c5aa71293a14900a7d4ef8de42d17e00a93390a2fb1fdb900b99270cfa74ef8f00b5065dd8e4f519900b7ef7007aec4a4300b3379cfb26877f500b709fb7f7ee31e700b12bfde5aa9277f00b3d843006ebfeb800adba7be026dd79900b11071c89931b2600a9604d0ff9d4f2e00a91a2728deb137c009f952c408c450ae⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,102630,0xad61f1f85dd4e5e00ad6bc712421da410000000000000000000a9c936a912cdbab00ab03929fc4f984e0000000000000000000a37aad04877793d00a54efadddac623100b5f9ed823ba3de000b14605d04b284d800b53516d0d054fc700af80c28a2af190d00b34b516d20d71e300ad729f3fc6acee500b12b750ee388e9c00ab182b4c704326500ad7626623cf55ab00a5cda72b5f8ecef00a5843628b2b5f71009d08b82a25c80c4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,102765,0xa9caa0d14c260bd000000000000000000000000000000000000a73fd033877479a000000000000000000000000000000000000a14683adf84dc2600b33f052573d0ad800ad980137e0e758600b185f9e9a52ee0a00abe272748adeb6500afa4154e255574000a9d41c4465b75cb00ad7f672d781396300a761acdd87b1f1e00a9e3d15382a2fb000a30743f01af584900a1e93ef2ec9b603009931e7515be4fae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102974,0xaf986818de5632500ab02b5498b863bb00adf1e0b77d60ead00a930f11bf8d948900ad0aa7115150a7200a7254b9c24c953900a9de755db675cf500a3a94cc561ad0ae00a71f2ae6291b0f2009f109d4c8da9922009f1dc313c29371500953ecb0c4389c7a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,104033,0xa350f3d0ab3cada00a35b54ba638823200a36225b66806b0c009f9361016bf9349009fcf84db8ad11fd009ff1c9343b86e5d82990cc7e1aba12dc009b11d478ad82cb3009b66383e3bebf1a00ad06b1f11abc44f00a748024c029952f00ab3c2e5db8dde2300a57ce5353af995200a94c0b747fc4ef300a366ca8f098940900a720c4c9639a65600a103c3e906fe63a00a348637f3a3185a009b99ddee6219a0f009b58a907c5c77a70091dd6df1e0d1d76⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,104828,0x9faa022a0549256009fb5c27f9fbbd2800000000000000000009d0f8608245cb8d009d33c0878bb138c000000000000000000095c5914ab32259500978b559b9acc93000a94a366b935e2f600a3981240798d94300a78b2e9f86e2f2500a1d7cdd8fbbc19c00a59f4a637063b5b009fbdf08d8a55cf400a370afecfd3fb77009d4bd7e9436dcb7009fc67d743af9d8700990f159a722324c0097de1a1870324b8008f3b21da1e011a2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,104821,0x9d160f34fa97f10000000000000000000000000000000000000997eee5198d4d0500000000000000000000000000000000000093896ba4e70725300a5a1ccf82723c5300a100735efa2355400a3f4f0b29a5dc79009f298658e951a3400a308ee1c466e4af009d1bbfd36313a6d009fdbb0e4bae959b0099a6c122b5f80e5009d2865ecfc88b840095392be7939b68d00952fe856e27e8c9008b7068e98b992ad⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104932,0xa30cd2623088c14009d473656f8ae81400a141bf88879fe0d009b7accc63d99ec8009f52c631f5b1f3d00996686cf4658be8009d2b54bda231b53009700c9c060af92500996390f85172ffb00914a1b2c1b4b9e10091666b1e28511df008767db15fbbe388⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105603,0x95a3a0cd7e59b070095afc6266fa6bb50095b7e12c1bdfeaa0091fbef4584658a0009320fd7e20dd8fe009334ca13ae8dc5b008b4baa3e31a218a008d6406c0c50e2a3008dc3511bc02f8e0009f56e67381cf5b60099a0511f058094d009d96cf86c009c920097dcacf1fad1e63009ba6303d45b60af0095bd3f51249779100996bd712d7583be0093413b6f848658a00959e52d340e1e60008dffc11dbee7355008d9488f0ec6f42a00850ec5a82c1cabe⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105840,0x930c2d5057d01b00093133879b09b71100000000000000000008f5ae83a4c36949008f86243b0b4e6da0000000000000000000891ebcab0c9b772008b04577bbe0641f009baaa371417ad1f009702bf8a00b42a50099fa20c0627cdc9009528ba292f4e67f0099087c2233887e10093180c0dd623d310095d47275fd8a3e9008fa26edfba2fbe500932277dbcb7c053008b5bf37ca2c483d008b1da907e3c5f0100816e20784fbcbc3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105259,0x8f535d6b4af8cf90000000000000000000000000000000000008bd176299063f8a0000000000000000000000000000000000008599b4b20fe41b2009903c54ee0e7ecc00933b4c55775d9ae009735c671325a63600916bef50ccb3ce80095465fd875c6a22008f5a2b11581b29e009323e76f3f51db7008d00cf967174ba2008f68d467215cf7000876ec29a366bc300085fa522e7a52578007988169230abba3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105180,0x95335b80cf914cd008f74bc72e6c93ce00936de649279adad008dace58ee69c61300917df5e128b1f8f008b90c63fb86d9bb008f4ba0c030b6bb1008914a9f2259ffd0008b7257cee11f58b008301088e6d7b44d007f2065048a2781c007315d90e499b5e3⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106532,0x8786f6de84c5b2e0087997e8e5f71c800087a3fc727352d5800837ab06ea0dc9f40083d8f3cc5462aac008503ae0fa11b7a40079515ef4bc9256d007d89522e2bdca73007f0c4fa9a24e20000916371d367470f5008bacbca9b380922008f9f1eadd327ffd0089e18889f651f2d008da0dd886a0580f0087ab228f0492ae6008b500a005037d7400851256c4eb6417e00873c3e8045f873a007f36abac81005d900770d453ce5870e200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108573,0x83994067f8b439c0083aa7d38eaffab700000000000000000007f8ef4245bba45c007fedebdc83333c5000000000000000000073fc3e8174921ef00799594917c8f806008d83d0b3faa8f100087d01265b51a744008bbbaeeee813f1a0085fd86ba2cc93d70089b2d7f5928d2a70083b5f0c7912a0d0008759ee8cb2ca24700811442d2bd07caf00835a93a00f2e3c4007b40c28616aafb90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109914,0x7fad4076737f3e90000000000000000000000000000000000007bc1f42559665ec00000000000000000000000000000000000071060af1bfa0e6d0089960c2b68402130083e35eef02988870087cae99f515bfcc00830605f662e1d520085bc0fae166363f007fbb611894cc42300835dc78cff94b81007d0de9152ba0c1d007f5cead76187eda0075e4dcab761a1b70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111008,0x859db2a8d38a195007fea67150a169630083cdf068acb539e007f060ed70c387850081b5b590961b3d6007bad9c4559c315d007f4953f1635be560077cf84cc34298b1007b1e1bb42bddd02006d39441eb14d86a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 245107644481181796210143108266826411132692568707218969565133807

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

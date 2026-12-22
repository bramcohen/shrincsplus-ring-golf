import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,32⟩
def factors := Factors.ofNum 5144 9337 5790

private def p32 : Recipe := ⟨0,65537,0xd16e8dc9d2849cb00d1253e3b0ed07d600d36e8dc9d2849cb00d3253e3b0ed07d600d56e8dc9d2849cb00d5253e3b0ed07d600d76e8dc9d2849cb00d7253e3b0ed07d600d96e8dc9d2849cb00d9253e3b0ed07d600db6e8dc9d2849cb00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨441,65538,0xd7a8f570a8815ec00d7aa417eb92210800d7ab1b94467777b00d7de1aadee8ec7000d7e8788759529eb00d7ee60a7e40ee3900d7254c6fe7f74bb00d778ec84ede07cc00d7a64fc7ae31b1200db16829d6c82b8d00d70cc3e6342975700db665ac2014842600d75890fe5bcb24000dbc2ac8865b1ffc00d7abb028933ef4700dd0fea57997aa3c00d7f220328d5e1c600dd2773d8f34898400d7c216dd418b63900dba09326210ed8f00cfb6ebeab4eb07d00d7a9da4894ef0eb00d7ab2656a58fc0800d7ac006c32e527b00d7df372dd1d205400d7e995073c95dce00d7ef7d27c75221d00d72693a1b53952d00d77a33b6bb2283e00d7a796f97b73b8400d95ae15617599c200d70d48ad3652ae500d9beae3b6618fdd00d759418088e063600db19247cf2ad2d600d7ac95007faca4600db53823dfb43f6f00d7f33cb270a15aa00db6ed1234f4645c00d7c35e0f0ecd6aa00d9de71b34279b4200cfcaac2cdf4e387⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨588,65538,0xd79f1bd3519711f00d7a1b06e640610f0000000000000000000d73f26cc1742b2800d74a767c8aaeb0a0000000000000000000d3285ffe82a399200d3d14de6a9a929c00dbe52917e3b283a00d7b74d484e660fc00dbf2e60eb7a5a8700d7bf289cb91f57900dbe5a6ff3af6af200d7a373e343769d200dbac309d31261ed00d751bc4d50c059700db20c64715fb3d500d525c8ac6171e6c00d3e8aa652d1f23300cb9d915bdc5d5d40000000000000000000d7a10849a8ba7c000d7a39e376b177990000000000000000000d740c3a3fa83eba00d74c19082bd91cf0000000000000000000d32aecb9af91c4d00d3d43f69e59666000db323de5e90605700d7b924eb599ee6700db3b9126b0e8e8900d7c11cad231b4a300db33dfddfd389e300d7a56293095682200db1051214d6ca8800d75362773eac42f00d96f1d0195b7a4d00d5276044ec4822700d3276aba91ea6f900cb50ec0a639c212⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨320,71948,0xd5d222342c32c8e000000000000000000000000000000000000d5116e930aa9604000000000000000000000000000000000000cf9e733d5eb018a00db9dc92fc494f9400d765500064084f900db6d1cf7fc36d1a00d7355a54a03a33100db2781df4f7c75d00d5d5ea881f9673300d99ecabe5e4d90900d51d9c4c5291b8c00d79af9bee488dba00d14a7591b47055b00cfe3670d3a625a800c71e3dfbc9d28fb000000000000000000000000000000000000d5d4d7f478942cb000000000000000000000000000000000000d5126af9831cd53000000000000000000000000000000000000cf945791b13b07c00db07a924c4059bc00d76794ae6b34b4c00d9d2fc36e7f9e5500d7374a701b7770e00d97b3d75bebdb0200d5d8a46ccd72ed400d90b81df9bc7d0500d51ea53f262fdfc00d709d0ecf7d3af600d145de1c83aeeb600cf2afc5a4bb71c300c704ab6fe015748⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨440,79432,0xd9249c6d0e8a34600d57df1812ce3f2400d7d2b267705cd5500d527136d35801b500d74da83e331f45800d380fb52af8163b00d593721447e6e1200d17e68b5bb4ade600d342bfd21fbbe7a00cd1dff5258574e100c9e9e1fb07c822300c19f20a42a2d846⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨527,85330,0xcfe7e31dd422d7600cff58299d382b5600cffe7514b3895e200cd54294bcc50fb800cd8a3c7fce3441200cda90c2ae3bda9c3cc524cad2ffd1fe400c7d06beb5d73e2100c940be47ed522b500d782973672ceedc00d33907324e087d700d71b9218f06e09900d1bca07d38dade200d56d2bb67962b4500d10246c8e68682300d38084dca68013100cdbc996624dc56400cff2babe869021e00c976ed08c1c787f00c73165c46e9166600bdc752defa9c6e500cfe89ccb2b91bf700cff63c472af19d700cfff2ec20af846400cd54e7555fc2b2500cd8afa8961a5f7f00cda9ca34772f6093cc52a2aae0aa5d6000c7d22052eef76c800c941987bb613f0a00d5f284d519a6bce00d33968bf42d728700d56fc05b90500d200d1bd300dcc697df00d3dbe5db208e59c00d102a39f923df6400d1f9cc5de0f490b00cdbd576fb84e0d200cf4e96586f7188800c977c73c8a894d400c591cb80696d0a100bdc9d2ea21f44bf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,89606,0xcd2e6ebdcd9b2ea00cd36ac19d7d59190000000000000000000c9a184f4e419abe00c9e0dcc34118ee80000000000000000000c1abadde35fad3600c516e6ab44aab8f00d50ebe84f6c24ca00cfadfe19857835600d379d29ca3789d800cf21c0ec37d348e00d1ccb6b4764ffe000cd3c666584c5f3800cfd11dc0188a42300cb058508635636300cd34aa2ca9f70ce00c5a69063e05839c00c35e378b172960a00b9fc4d6cfeaa2c80000000000000000000cd2f4f61b1c9fed00cd378ee356421d50000000000000000000c9a2fbbf4c6a9c700c9e262c9ebedfb60000000000000000000c1b08e5debcea5800c518128dc2829e200d35e564b79bbf0d00cfaf1816271e1f100d1ebd27ccd6425000cf2284f8fb180b800d12d2c73da5263800cd3d4aa573f774c00cf325eba04ad3dc00cb064ce13446d7300cb9b91c5eba5c2a00c5a7e568702320e00c1d2a5ba652da6a00b9fb8fc2b859b47⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨663,92003,0xc96eecd4d84fb30000000000000000000000000000000000000c706afa9bc2a1f6000000000000000000000000000000000000bf521fe5e9333df00d157a8ae5c4de8700cd0df9b81b7e04d00cfd33853bffa70100cb62362b0b93c9e00cf1511cc75438c500c976f68b9cb53cb00cd10552fe1ab07000c7280b83f201b5600c95caae43f34d1e00c17f42949f5112300bf809fddca43d8000b5cb439b7fb3e3b000000000000000000000000000000000000c970713ffbb7348000000000000000000000000000000000000c707dbd409ec457000000000000000000000000000000000000bf54e432baade5800cfbd850597f005300cd0f07d46f0a46c00cf30ae4c9910c9e00cb639e464a9143d00cd6ad7ff7e2370d00c9787f5b1aec33500cb673041cb491a600c72946aee5c8b5500c7d10b2e12446a000c180d1c24165f5400bf01928c87cd4a900b5ca759e752b3a7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,93604,0xcd0bf27f136b4db00c943b53c91f489200cb679613c2ba6e800c79fa47af4589fb00c9a09d78729d71e00c5a7fe6239eefc100c7899ada890bebc00c3315a8fbae9be700c3c961dcc01832700bd033ccb629efa800b9e066eb7b950ab00b131128c4ec7619⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨524,95572,0xc19b82f129478b400c1aa83d4408cb3500c1b45e69f42384200bdba128877e9bd600bf083711d8ee8f000bf20d1603f08b963cb53bc27e0f6004600b7b82eab097128500b92c5706b00ceaf00c9da5a572a3b0a100c56ecee3cc32e2b00c9343fd584da9f500c3c8d3aebe1db3400c75502d30adee7800c1bb1508b3aa31200c529d767b44227b00bf306e0e25642b400c12164af540d8e500b95d73efc80833400b72868c38efb66a00ad950f4e3ba135900c1a1e9dc491ffb200c1b0eabf606523300c1bac55513fbf4200bdc4a2b1452813700bf0d7f263f8db9f00bf261974a5a7e453cb56ce321ebca00f00b7c7be88d5752bb00b9341ef5960eeca00cd1e38b2c8434fb00c573515eb5dcc0900cb73fdc8bc0394c00c3cea4b286a42ae00c99b87188eee5f800c1c17bf3d382a1100c7676e62b61895a00bf35b6228c0356500c35d3c71557f1bf00b9653bdeae0a34f00b965b3ed7f5c83400adaae858967b9ec⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨774,97303,0xbdacb261ad407b200bdbbefc6f66ef290000000000000000000b9da77b88e1cb6000bb1bc20bbc4e0590000000000000000000b1ca03dbd25b3c400b50f77cc56994d700c5fd58533800c9800c186e63d6bc75a700c545256967355eb00bfdde35c791b01600c361acfef531cff00bdc69218beb8a8e00c135c08aec6cfae00bb3adcedb86591900bd4ea5416145b3700b5937ffd7973bbc00b3581779e7af9fe00a9d9ece12ad8d3a0000000000000000000bdbb1944d1a198c00bdca7c9078919090000000000000000000b9f2673a763afcb00bb2826324a191b5000000000000000003cb3317bae311827f00b52723fd4bc8a1c00c93355e376b2b9a00c191336773888f700c78861d5e2fcf7e00bfeb456170fb2e500c5aacfb4ee05cca00bdd538b4691534b00c375ce0ba6b0c3e00bb4785dd2cf532100bf93d88d96530d200b5aca3adbb7018700b59f3ed4ad0881000ab1e9a6fef377e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨902,97986,0xb9ca6e1a0d9fdad000000000000000000000000000000000000b7184eca3cbb84b000000000000000000000000000000000000af653dde476adfc00c309d30a791896f00bd96cd83ebd218e00c1518f01773cd2900bbef274ea784c0700bf6ebca3ad4664000b9d73cf1ecf9cd500bd447076a95f9d800b745c751f49cc1900b96cc75658a4e0a00b1794e0b4b2fffc00af7b9a460b5b02400a5bcb74c2f79f28000000000000000000000000000000000000b9e3d3e9354372b000000000000000000000000000000000000b72e696ca9d741b000000000000000000000000000000000000afda35a7d8233e500c540cb1e73831cc00bda87700a0350f900c3975c83d4d4f6900bd032c336261f2400c1ba92c5c5eb22700b9f0ebe565e003f00bf8787783305d3000b75ccba42b3ef7a00bbb835cec39978e00b1aa903db944aaf00b1ca197ce75423e00a72124ba5ccaaa0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1117,98169,0xc14c845319ef6c400b9c0b01fad0efbc00bfa56338494de7300b91203638dbc8bd00bdc7f8985d9fbfa00b706036dca58bed00bb8db1436e1e87700b361cd5a7ac0a2600b7a8dac33db531f00ad69c9f02311ca300adaac8eeeebdbd700a1ee7b21b86545a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨671,116937,0xb3c49e9cdf3912500b3d6fbeba57196200b3e30b9adcb00de00af9da6403b70ba700afec8e3b7268f0400b10cc1f3f7255713ca71d732aa634bfd00a97ec33c1a3eee900ab05b4b31fe68f700bf05b3e889071db00b9353ca6a5ac9e000bd162f89d62a49c00b739f0be287f45700b9f3f53a14b674200b3eb4339419607f00b76799c5b4758ef00b11b05c4203497000b334784dde6a8a000ab30bebc65051f600a92859efdc3ef3e009f27bb62f46e8ea⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨305,114815,0xafcbd0b490c213500afdd49b36fee6fb0000000000000000000abc23231e261f1100ad0bff58befd3ee0000000000000000000a3834f11c4d70d600a5cb78494990ced00b9f2becb921b4ee00b524576fc2f7c1a00b90e21de0f8ccb000b32f08932e8574c00b5f2d8fbb4ae08f00afe97fdb7d5c6e000b3789be94a8036000ad28aa7043f489300af6b33d7fe7e97900a75928563f3e15700a53f7c15115647e009b46826e7dbc0f7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,113351,0xabeb902d747c7fe000000000000000000000000000000000000a90ab377ec24ac9000000000000000000000000000000000000a1227df6553b4ed00b5ef2acf8ed458d00b121bdec7e0847a00b51027a05a2cbd600af317c34c6890db00b300ac965b0d05300abf9bf97f35efe300af8df8383a78c1b00a934f3bca8299c900ab8ca9df562145800a339749b4f82b1800a15913aaa9acbaf009727dca2132ebfa⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,112671,0xb1fe972e296812900ad292c43fe7a26600b11a1a36dfe4cec00ab3ae82963a63b000af0ab26d4e2618000a904391b7e7ab2900ab97a8e3d780dc700a52bc252ec1f2a900a77c30651d63af7009daf88673ae5ec7009d3dec3600910fd0091a0d31df8896ab⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,113486,0xa3dd8499b291efb00a3efef3be8b835000a3fc07aba8c4955009facfbbe229e38100a100e125b1fa77e00a119080e63970bf3c95f91454d9745f8009969b59a03ad2e00099ef4b1dc6a5b1d00af0ac47b911981900a932e1cee2a09f300ad2380169d0b21000a7407c74021238b00ab0d5d3c077b83d00a50222a041d9cbd00a788ae2bfc5258600a1285b822ea1b9e00a34208d430dd5ea009b208623d45383000990d4727b54c73b008f0dc76e633c7ea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,114552,0x9fe6321b9fb6ad0009ff84395ce8419300000000000000000009bc72f331c9fc9b009d11105df749b31000000000000000000093706b2848d2cf00095b73df627a328100ab1113e33e1e44800a5366cb7e12731e00a927f3e8d01d84800a341c399d629d6a00a710867d73c45be00a10270ecbe6de0f00a3948dc03c0a2d0009d2f78dd474a3a8009f7329bb2ad13a700974912d943ad52d00953c5901bd8d80b008b3566d705070c4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨301,114841,0x9d00edba65a68c1000000000000000000000000000000000000990a79e78915e44000000000000000000000000000000000000911963934e0439e00a71713047dff79e00a13acf5d18b613a00a52e42a235fdba9009f46a3ed4c8592000a317b15654a3570009d0858ebf7d741a009fa578821611747009936b370094e2f6009b92993858659a700932dee47bffd96900915acfc9e63dd7b00871dae28fa436e8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,114993,0xa3205c08fbaac53009d42c6974df5d4f00a137d54b744d61e009b4e5e9717e05c1009f1f96b239fa6f500990cd0082eed411009baae1a431cf40e00952ac43ba5da2c3009781d4955ae21fc008da5de7c372bbba008d435de9024df8000819959762107086⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,116053,0x93e940f29d958e80093fc473432c8c7c00950462eca770bee008fad6a95bcccf13009100f4a368532a7009119071327e0ffe3c85fd9ca5665d057008965a04987c82780089e837fbab0f1bf009f2adbdab6ca1b800994a9ee1026e025009d3f2d104369c670097513aa5dcada0a009b1fc26e1b81f52009508a4883949dda009798dea7bc7d9f30091284d893b98f1a0093484efdb30a839008b1c123ac65a039008916863e76fc8c0007f10a0e22c70fb2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨236,117027,0x8ff166d982c23dd009101fc95d2ce5de00000000000000000008bc9bbedc659fb4008d124334ec7c28100000000000000000008378be5c06e4c020085b6936a4b9d8be009b2f162bdf64da900954bd0e91c92d8d00994186a6791774d00935094aa7456dfa009721b3bfd246e8d00910878e923b3bee0093a52c9e2411351008d309dff59c56b4008f7beaca430469f008746ab05ae8843800854b78dd96f1b71007b3b8cac9807059⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨263,117100,0x8d07412d04afb43000000000000000000000000000000000000890d41f4ba0113200000000000000000000000000000000000081212500c184a40009733cd588ff22be00914efda62e570dd0095470481a3f95ee008f54f6a94051333009328ed7568ad296008d0edc8f16e4b9f008fb7ac3efce6bc70089397e1315797e4008b9e487c80be25200832f7a12d74d5eb00816d2e8ce74e9a200772646d4c82a393⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117045,0x933d17ced6d1e88008d5701ed1792e780091510138160deb2008b5d477889792aa008f31add88ff35160089145eb8d23238b008bbf125c8f8506c00852fa3162446dc80087903511fedd309007db296380150b28007d4a7a5c272cd7d0071a16986fa79b92⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117679,0x85001c78d518388008509794f7fba9b000850fb8d7100725e007fca692ecf85b2400810e9e32c51ed0600812607817acf75b00772be69f2394912007990578398e4866007b06e56adde1926008f45bd5bb15c67000895f91a250c00bc008d573c6ba1572c3008761e435b0a4d91008b322a519256761008513dc19413561f0087afd6ceb95aeff008134be0214a36da00835dfa20b541dc6007b2eadea2e6257700791bb66cce7b002006f22863983c642e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118000,0x8100be0fb4d3f1b00810a1862da97a5700000000000000000007bdb48b889a76e7007d1b57939c8ab6900000000000000000007335d954da653f70075bb6536a539484008b41a1c08f79c2f00855a2d6c22f4e1e008952206a655f4fc00835c1b3e584526300872eb0c8114f95300811089ea4b7ebdf0083b5fcbad00600b007d396341c982701007f8aa1bc84280ee00774ad86c4729c1d00739f5dc592c35a20065017e8687cf740⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117691,0x7d052e20fde59420000000000000000000000000000000000007905094820cb4760000000000000000000000000000000000006f405195f2bc0f20087392e8956b553900815108ce514988a00854a6fb13a294c1007f54a4cfefef3ae00832a05e994007d8007d0cbe1c393710d007fb4e2e72ae64d7007931c2086228e46007b900700341c033007305bc42ca3c42d0069b9721e7494b82005b9f5ed5c9bfd3e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117599,0x83324acc938cd6a007d49b80fc4ea262008142e61b2cc0519007b4c90b53ece51e007f2136d92d61a160079028b2aebda995007b9bd489251190600750c24c71ce7252007751b2c754493d6006b753b80361a65b005fb7ac4a97a3fa900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118957,0x739b6d1589433960073b3557c23e633b0073c0dee02e6d1ad006f18799e5734f1f006f73d5d4afed157006fa0d04946c761d0061cd2e7b3062a69006719fa56f6cfa5a006782052cb49e5e6007f26b67ff56d19c00793baf9b2e7f17d007d3142b900475e40077370cfdbc122ae007b06bc1c864959f0073ca181f688f414007757337d5869b3b006fbd3a9080b54360071a91b6854d4de40067bf8784ab6535b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121133,0x6f66936c47c3587006f7a638095ca9a7000000000000000000069ceb6f2fecc145006b3c29b70fb26bc00000000000000000005d5b61aa8aab0ad006322c44c5e92054007b0d4f4d96892d500751e3530f13396c00791165aad6539b1007313a8b53499c2b0075cab687ef385e3006f87826e17cfc39007326ccd93aabc5f006b706302d7988a6006d906bd8a110b230063cd7a7212145980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122779,0x6b3b7b8d66372bf00000000000000000000000000000000000065bfcb3f185074f0000000000000000000000000000000000005966357e55e4edc0075d8b680c55ab6b006ff36723e136ac90073d94dc53539e9a006dd9eb2fb5fb5520071870e60912baea006b49bb6c7bb5fbe006df2f869bff65760067298cb3962cffe006968580d1fbea70005f5b9ae2c1e2fa70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124012,0x71938e3cf124d1e006ba87656dc41c87006f8f8b92e00783b00698da2bbdcc60d7006d449413171bb3600670d6978e3045e6006991a6302267b720061ab9bdb5aaa2bc00651338f116c88e80055ac3b07be0ebbc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 126557852040005085780176067512331148288007326700597514336564

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

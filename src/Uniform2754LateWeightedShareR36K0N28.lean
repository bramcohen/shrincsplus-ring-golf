import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR36K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,36⟩
def factors := Factors.ofNum 5538 10716 6257

private def p36 : Recipe := ⟨0,65537,0xd1a4b0e08051c9f00d1508d8066a7d4c00d3a4b0e08051c9f00d3508d8066a7d4c00d5a4b0e08051c9f00d5508d8066a7d4c00d7a4b0e08051c9f00d7508d8066a7d4c00d9a4b0e08051c9f00d9508d8066a7d4c00dba4b0e08051c9f00d9014856b0e6bd3⟩
private def g36 := p36.grid factors row 36 Table.last
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) (Suffix.last factors row) ck36

private def p35 : Recipe := ⟨658,65538,0xd7dcd69c97ef1dc00d7de0e42b0dc0c100d7dee080f42461600d90905eb198185300d90e26936ef4b1f00d911344203c1e1800d728b586bd7c12400d785ff0a9d55ab600d7bb3d02f7df50b00db3c38a155183bc00d730f04c059971600db953db31ae00b600d7852df78abf4c700dbfa40da26814d400d7df74516dda5a300dd2dce55b376a7400d91330c5b4c57f100dd3f6242760e49200d7db4c96ee7749e00db9f4c64873006800cf9eb87aec491bc00d7ded2f673e603700d7e00a9c8cd2f1b00d7e0dcdad01b47100d90a3ee3f54cc1500d90f5f8c4abfee100d9126d3adf8d1db00d72b74349295b1300d788bdb8726f4a500d7bdfbb0ccf8ef900d9c4187642506a500d732181d3f7b5b200db21f1c7b6c1d8200d786b750afb575800db6aa1ff5f64f7a00d7e170ab49d13fd00dbb0d9c177057dd00d91469be9090bb400dbc7a6305c6668200d7de0b44c390e8d00db11b39b02f663a00cfc62f5e8f75946⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨819,65538,0xd7c1a61e3b6a7f600d7c4151326623010000000000000000000d755126022e5ab900d760606e55432070000000000000000000d3245fbcc1510ee00d3d9b9eac31832b00dd0bb124744a48d00d7e3dc950ab818800dd114e7956f948800d7e8b58e339c5ca00dd0799e6ca27f6f00d7c5cbfa0edfe3800dbcaf22d008777100d767d3e1045c60900db2f5bb6ae52d8e00d52ff8fd69edab800d3ca0da9ae3a28a00cb730757b6289520000000000000000000d7c5f805d76814a00d7c86972bab3a2f0000000000000000000d758f7c01f3503000d764511b81765580000000000000000000d32de2f663fd1d400d3e41a5c808cd5700db8402f0db6aa2100d7e7e56729d26a100db8d0455bb94ec300d7ed020b5a1cc4700db7fd710ded6f0400d7ca2215f3de86600db4f4849a71596500d76bcbe851eed0400d9bb13a5cdfe70c00d5356bd1667580900d33dfd3a34083aa00cb494542dabefee⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨419,72324,0xd5eda24010d8f7b000000000000000000000000000000000000d51e89fdd0e8697000000000000000000000000000000000000cf91857056903dc00dbbcadcd7fe449300d77f505b7821e7000db86138d1862d4200d749c3aedfc37d500db3975eb5e77d2400d5f1311a721a1a500d9b395eba91a7a100d52aa4414a7f9bc00d7a73f3e3e0cb5d00d14b250475e5e5000cfb6cdbaf2c43c700c7045ca72042109000000000000000000000000000000000000d5f57042529494f000000000000000000000000000000000000d5238c688e84eac000000000000000000000000000000000000cf9810942dd215000db454f2b37f33db00d784a1a590c4ab900db1e6ccf471571000d74e96b01adeb0200d9cdf88a90d762100d5f907288a0737800d942ad4c602b7a600d52fc230cff928700d73a8777d83fe5100d14fcea8c6aa3a700cf3845adf73f55600c5f965f85b9a3e8⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨540,79721,0xd962c06a6b5740a00d597a5e960afebf00d9198a7c74457f200d539bb70a4ebfe100d7901ffe04a4ee600d397e598705c32500d5dee32e92941c000d19239915bdd74800d375f222e6c737800cd21534ef5ad3fd00cb02605c388e7d100c18ecc04faa4f04⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨607,85534,0xcfff22a2532cc5f00d106c8d9f238ae100d10b864250b720d00cd5ee9df09d1cc000cd97ca6874cc80a00cdb832cda1adf9136c52427a657f063600c7d3b74f230431700c9436bb6e10681200d7990ea7b1b603100d34af7a6afe3a1100d72b3d6330222f400d1d4ad4ba0567c100d57fc0114fe377d00d10ec0f2116398600d391130e9f7d1d500cdccc365ed9e02c00cffe6e958487bbb00c97a3be0b71d88100c72a3fb6b9db9bb00bdbd9c2b548f26000d1005ff7dd54f2700d1079780a5f73d900d10c54e90475b0500cd608ea52a8f1b200cd996f2e9589cfb00cdb9d793c26b48236c52fa81b087f9b800c7d7653682ccbbf00c94542aa90eac6700d72ebfe365f36f500d34bd07fa237a4400d5bd7ca9e2e683e00d1d5ecf8dfb2a1600d51f13c5623652e00d10f8f98c52227e00d32eecaae7e640f00cdce682c0e5b51d00cf89b97bc0bce9800c97c12d46701cd600c5c410bc508b05600bdc2c228a3ec60e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨684,89863,0xcd38f6b5585c33600cd41a07a47140f00000000000000000000c9a955b7949200400c9eb68b6c42c83a0000000000000000000c1a79d31c8a907a00c517889136650f600d51bb3b2167005400cfc2215ffd1e3e200d38a910ec4f301e00cf2e23378894e1000d1de9e09c2d13fc00cd47a65ecdbaf8b00cfdf401bf6cf7f600cb0bb5fe61f4a6600cd39716834bb19200c5a8ab5a06a680100c3569e37bb07dd500b9f008f925996c00000000000000000000cd3b024ed7da3f100cd43b0db2590ead0000000000000000000c9ad0790d957a6800c9ef3c4bd95199a0000000000000000000c1b74ec10a85d4300c51b5e8083f80e600d3a568a1463dc0400cfc4977e463d8f100d326d28156f421500cf2fdef22b8c9ec00d16739a2127634100cd49ba0125b1fef00cf6a84a827935a100cb0daa7ce9b20b700cbe03f80e2496c500c5acda10aa3615200c305f8f0fea9aa200b9f57044fe44860⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨727,92300,0xc9779a370b176e6000000000000000000000000000000000000c7098e969b41a20000000000000000000000000000000000000bf4d4a85795ae0e00d1643373486f98c00cd17820a097b25300cfe27ecfde4025400cb6d3096810449600cf1c9e91f70358600c97ff977f64f0c900cd15b86f0dd0cb600c72c185325d593900c95fb94baae17fb00c17e830e580b0a700bf765d3daf0302f00b5bd40220049677000000000000000000000000000000000000c97b6ab3f8e2ed0000000000000000000000000000000000000c70ceb3a8d823b9000000000000000000000000000000000000bf5990beed436dc00d1090d25c7265f300cd19f175707f31100cf693902adc37fe00cb7087979450ad300cdabf05c75dd73800c983d41aac0e9bd00cba4992c9419b6a00c72f99224a8646700c90d6df202da5fe00c1854a2b4da5c6e00bf1fa5189ea052100b5c59d8380a7b6a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨791,93892,0xcd3b6ae43093c1c00c94df2beb648bc600cba5e0d8b221f2200c7ab6cabf8df26700c9e6818855af07800c5b1f4c530d922400c7c8c9e1a33e30500c3367c54cb52c9f00c506fe4d4b8574800bd065f39544182800bb0a41773618fca00b134cf913b79b67⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨601,95773,0xc1a29509cd7455600c1b1f02c69fcdf400c1bc0607d8d676d00bdbfb833850dd6e00bf0bc3add3c360d00bf24c7d66266a5336b53c7edeff08a6300b7bb584b82aeed400b92ee43cbde9b1800c9e5ec63fd8ab2400c5777dcd790baf100c93b127fb39793500c3d28255c9dbf7e00c75b8ee1451bb1000c1c2e5085b57c9f00c52e8c4210c89df00bf34a7afcdc5c5600c124d688e1c5d5b00b960992b553defd00b727cb5bf6eb24b00ad8f5cc939fd55800c1a95cdf5f8cca500c1b8b801fc1554500c1c2cddd6aeeebc00bdcae9e0cb8fe2200bf115c84770466700bf2a60ad05a7aaf36b5702c613a1991a00b7cbd62a0cf395800b937232c030c05a00cd330db3df0258700c57c3ff1a11cc7700cb8e2fb8f36fa7900c3d8a923192fae200c9b73dea21dea7200c1c9acdded703ef00c77e5bb1de4609e00bf3a40867106cb000c3721640ad948da00b968d81a9a6044000b975d2b91165dc300ada74ed57a5a0b2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨864,97449,0xbdb2372aed4b76f00bdc1c0d9aec60bb0000000000000000000b9de76499d4b19400bb1e7734844a4ac0000000000000000000b1c5365e36a2b3e00b50fa31aa16adff00c703448e18ccd4800c18dc536952748d00c54a7ec774cb4fc00bfe5742101140f900c366c0fe0ba91a500bdcc98a7af6ad0800c1396e21b034b5c00bb3e0c4eead7a5300bd51592daecbad700b5950fde478393300b350cedf6cd48ab00a9cf3188c0473d00000000000000000000bdc168cbd726cbd00bdd11a9eb3c23ba0000000000000000000b9f7b205a4d757100bb2b87f19872f770000000000000000036b3310ce0d80a0c800b528898d38baae100c947a93bb4c79cb00c1989db20cf004000c7a1ad89025291900bff39093b178cc000c5c564170fac8e200bddc0dc5bf32e4300c38c1c7703381d600bb4b65f0aa17c8300bfaa56bc03cfd8000b5af843efa4290f00b5a9a7f1cd01fbe00ab1996d1f80d0c3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨997,98098,0xb9ce7c120c69aed000000000000000000000000000000000000b71978af60d219e000000000000000000000000000000000000af5f535ca724b3500c30d484c94f75ab00bd9bf7ea0d9e86400c15588d3a39fef600bbf4c28f35d393900bf7269fccb08efb00b9db7f79fd4bd9100bd46ebccf3b432900b7478dcdb0c366200b96dfd6acc44e3500b177aa82c3a567a00af711426ced181800a5aeaac089882b0000000000000000000000000000000000000b9e92f788f7d2bf000000000000000000000000000000000000b730ad3f36bb0b1000000000000000000000000000000000000afd7ba5a17a16e400c554514708a33ad00bdae84e1f36f21d00c3afa113b7e1b8100bd069218bd882f800c1d42082427823200b9f6801a703798d00bf9d2930dc5dd3a00b75fb926ad654c200bbce892c60776f600b1ab1a151d80cfd00b1d2707fab9035c00a71a14a3135c239⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1238,98272,0xc15f2d6a603198100b9c57245bbefb4400bfbc841453de33100b914a2f671b511600bde01e4ea554b7900b708048ee7f391d00bba18db38fe2dc600b3633178a828c9b00b7bb64e8a4a8c7a00ad66c29e625ebfc00adaee9328f6be4300a1dd986890dd109⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨719,122900,0xb510e7dd917210500b51c73865d8a80700b52408b7a749ace00afd4a759a4d6acd00b1183c254b71efe00b132648b0816c6e36a7238f42d1ac07000a993c4b19ec367300ab14f61bebdd9ee00bf7409922dcaf1800b9a10b1aadf8f3a00bd784ff7b352d5f00b792572eba9407400bb4085432a1c13000b529333d2663dd500b7b45725fc5f03c00b142fdd6365193b00b35fc892308b94200ab42e8c3726101f00a92d7c831358507009f1af1a098bf45a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨283,119286,0xb10d35c1be69f6500b117ece78c13b0d0000000000000000000abf1fa15135344b00ad2a66101d382970000000000000000000a3857369e9df3c100a5de555ad7ebaa500bb4f649cdaa94a500b5768d116787a6900b95d71827ecc1e700b374e78187df82500b7351955a02687100b11f6b4ac87dd6500b3bdf5ab65106fc00ad4b6f63d3fcf8700af9797789ed1fa000a769ee78e73323000a53eb92697b4921009b348540890b570⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨314,117095,0xad18fe0d41f6af0000000000000000000000000000000000000a921d1eca4cd798000000000000000000000000000000000000a120bfbed5d3a4100b73fbc26117705600b1658b3053b991900b553f028d9c30ed00af6c29b3088b61100b334fce4c2a3b2f00ad217d8a0a6fcc900afcc6704f2981c300a951f5fcec8f4d300abb5d369cd4e73b00a342b8ee91ba58f00a152e2ff4223765009712518f599ec7d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨350,116017,0xb33f737ad24bd4900ad63fae6433c70300b15686fe57d19cd00ab6da5768ec8f5b00af393626251f03600a923403f97a690000abcd89be8d5b20c00a540c662efc553000a79b9933cf17e17009da8faf405b7036009d31a9f3d6bfba30091681f7f6391cbb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨309,116637,0xa50515816c0a3a600a50f63e6192fdd800a51628b8558aa68009fbf5a37e221bc000a10d0928c8ebde500a126e18c0d8694a3695d5b75dd075b3b00995ed0dea9e1ca30099e25f1e31350c400af452a10eb7ebef00a966841845dd31e00ad5963b4b73d13700a76b8d678a7ca8700ab3530da8cb7a5300a51ac54790fd1ee00a7b29d09a064f3600a1374811cb09fc400a352592310d2f12009b19713e389746d0097ef0c82aaf9578008dd8b6ed840a83c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨254,117609,0xa104412b31ea77200a10e394c70332ce00000000000000000009bcf3c1fc0c7470009d17ced29e02f89000000000000000000093527c2aa2854f20095a4049ba74573e00ab4504fc63a0d5300a56275436ffd03000a956c00b814bc6600a3651b1013e09db00a7320a948a22d6b00a115303bd3c44f000a3b665756f1eaf6009d380cda953c6f6009f7edb2ee2fd03300973d4a621f9e03d009520fbeaf19bc9c008b0c0759d452e05⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨285,117846,0x9d0d5d0683f3432000000000000000000000000000000000000990a1ff4562a3360000000000000000000000000000000000008fff1f7480fa28400a7448c42aee871f00a15f7f77e9d054b00a556305a8fe6cc7009f62a217aa61f8c00a3332703162ec3d009d156c834b99bc0009fbeea41a791f6500993881991e56b57009b97e76930777eb00931d3463d63a81b00913730ae507bd830085e3515cddb069d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨321,117968,0xa347b0b4a4c6995009d6056d5b6e6d3600a159112e4c3d314009b6304fdd8391fa009f34cdfba47f47f009913f29c429169e009bbabcc6ded728f0095254f7c0c6412000977e88d0be0688d008d7ae3666f81834008d1a27a56ea151f00813f66ad9b0a943⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨279,119036,0x93e9ac782144fcf0093fd33ff0aea30700950503c573d396c008f9906c9f16de3d008febfa76759564700910d9f2147bb9a73685aa5335b81ed2f00893aa0a67b74a200089afea4365c9093009f4bd7d9a1257e7009960b823212af99009d591d37548b0de00975de92ec2d0898009b2dd0564795847009509624ce4901fd00979d8eafe46e3bf00911c9e2dc19228f00933a64343cb53530089f7b23033b1b710087ca849cd3b052d007da8163d4a46ad1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨223,120039,0x8fe61fbea046b84008ff8e5de05bd06400000000000000000008ba7c83f9dc46e3008bffe8c0c6f40b600000000000000000368335f26fb9b7c2800857ab5c0eb895c1009b48c8618b9dd4f009559e6579100aad0099539e2e4e477280093553631000665f009728c3b8511c44600910301fcd81808e00939ffdd4ab8ac0d008d1d6f8c7b96e4b008f64057d4a91b5400871d2d2b9b3620300850d81737df22cb0079e4f20e98446db⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨250,120133,0x8bf694dddc627fc00000000000000000000000000000000000087e7dfd1b7852ca0000000000000000000000000000000000007fd65f2c9823129009745f29fee085b7009154fca4768b8b6009551216fffe95b5008f5170c4f9b20a4009328ca056c5a261008d02d95cc752367008fa7bee3345ea1300891e5a20ab69be9008b7c3214e7d81520083026b0fb2ce269008124b856f5adc140075bc09c72e04e37⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨276,120086,0x93479f85a417828008d54c5c62f71b8f009152f912fd71c31008b515fd334aabd9008f2a1d0d6519e62008901c36007b558e008ba4733732d491400850e03064de83ab00876697723d88d7b007d5efb2b5b75054007d0dfd6aa77375700712de035462bff7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨216,120993,0x83cbc48d68fb5840083de029e585fda20083e9fdc8cf1a833007f7d4161c8041bb007fc99e3b81ae57b007ff520e697eeb0f36759acae64e0566a007927a2e696c3bc000799448f76a1e9ea008f4b324034c57f5008955283bfbc762a008d53004c2382a2500874d274f0751cde008b24016d0c28fe60083f2276c89d270b00878ae4b5663c06a0081085e8cd4f9a2e00832ab765e8329a40079d6c767fae45b80077c5daffa513225006da2f0415687d33⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨168,121801,0x7fcba8a968de899007fdd400e67354f200000000000000000007b8fc38ee271354007be144dc323cecf000000000000000003673306229a37a028007568b21005e83ad008b48143cf6997df00854f3f52ff11f7200894e2ab83294124008346342f349daee008720486b0396f11007fe98a666b9953700838ff451c28baae007d0be4d5c9379be007f5549f309c525d00770d8176eecd8b00075106db1631debf0069e4ac35c9a06e3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨199,121690,0x7bdf20a9c2d97ae00000000000000000000000000000000000077d0cba77dd31610000000000000000000000000000000000006fd1a247bbe4584008745f28b9712c9500814bdcc23af9b8c00854d04abd7aa000007f448d5d8d7ead0008322089f7b39d1d007bed5b8626580cf007f9ac2a57ceadd800790fd31be72d49c007b6ff73da1c8a0b0071f0c1a7d29458f007129ef565f9f7f20065c0b1e4d17e888⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121460,0x8348e6d18a9d02d007d4d8d878c6e3bb008150a874cb0f311007b46deb3345e0fa007f256b63946759c0077efdd8790588cb007b9b547f3981cf2007503a6a35f9fd6800775f449881d55d1006d5c8841094c337006d0c1ffd5b1c5f40061378fac197026d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122003,0x73b9aa25bbf15ba0073ca76932cb6d3e0073d5ac76c9fba86006f705dde6df80ec006fb7317f38ebf8e006fdf3bae5721f28006528c75955f48d10069130142ed8d80c0069779d474541415007f47ca508bfa00900794b41e5526aa74007d4c65bb89abf2d00774089e097eda18007b1c47882d7df8c0073dd18fe9639bf500777e460b5fef231006ff8656c5fd2c5f007320b9abe6a513c0069b76ce9edd496d0065ead3f16a31439005738d07a064e406⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122565,0x6fa84ac978d6ba1006fb8ac819b947eb00000000000000000006b66c986af660a0006bb324e2e5f739600000000000000000005fc611fc50a9fb3006512f4b935a916c007b3897258fc2bcf00753ad7bb68710f300793bbe6bbd9308c00732fbe452a26aac00770e239e4e9f2ef006fc3f86d1c2254600737245599c56753006be565bba693f93006f3204fb93d9aea0065b9af16706b78a005d1bf03f0a0c1ed004dab91e5f53011a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,122531,0x6ba2781105ec2d8000000000000000000000000000000000000677bd3ee0ee87dd0000000000000000000000000000000000005bbf87b36c203b2007728e59668f8b1600712b0fc32718be600752c3e1e7757d9e006f2118fec33c8da007301c8acd311b2a006baf56b2cf2a8c8006f63819a7298a340067c4b73ac36ebdc006b286083e37f20100613fce01c27431a0051e1966c97b954000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122732,0x7319c3f4b224762006d1b9e40f84831200711bf20d9bff5a6006b10c2d7b34c675006de24e6bbf59a1000678ecf293b62627006b40f0c4658651100637702af8beb3520065d77e3e1c3442d0059040e42fe2690b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124453,0x632c6428fbc443300633ed496235419a006349454ea538b16005d627722a141ad1005de23c8f5e8d98d005f109202f5f415c004f4155eff144307005388f1fdf7ed3bd00550cf73f276a5eb006f0575f8d66f91a0069059773073a56c006d02194d98208870065e9adda944b71a0069a2e8b31151a040063506271e4a8bff0065f8ba392443127005f2470b5296c95900610208b632cc4e0005537d2c3f678b090000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127113,0x5dec1c8555b0503005f04e510a65a391000000000000000000059002a964bfe1d00059739c524945040000000000000000000049e4165b7edea1e004f953161c7214610069c9b445458fe5c0063c5b33adb36fb50067b9278a20f776800619d200df62964a00655a8941b1366d4005f0eb69dbf044d30061954f206d616e40059baa6c9c2b2488005bba6540591f0380051418adddee99180000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129422,0x59918671fb6d0d800000000000000000000000000000000000053ba90d946e825100000000000000000000000000000000000045f32cfcf7a4ca700657d04ef57700fc005f76adec279948c00636829c81acaf22005d4dcad99d0ca25006113e1d5ab312d00059a611c69bbd453005d3b1a07d6ba10300553e709ed85723a00576ce2c584346b4004be4661841a9e010000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,131466,0x61306cd7c92a5b0005b2943bfd199cc5005f1aa79593607860059035548f6c683c005ba56af56bb407a00553a68966e415da0057cccce4beaf0a7004f8ac8f7461bc9100530581ce57370c300432a60669bba16e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 109357853722546881318626529368526368125409160818295453312
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 137028171401191574788973445739436898060914530848800420083
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 168907056135283980273986470155963521299968370783613747583
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 205300693464102074836773020017661255818193244662848189701
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 246521443310076529204692516371553901476838500285441708098
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 292888649344751458867147980703361142651415226206198211980
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 344729568796503296855973489248449106714315201922841209832
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 402380418487802300246860757800523860742142726637857499509
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 466187533520789278805715752404654465604842060636760721539
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 536508635691543716374709429996806718718724564483674664230
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 613714209398464838253129151445736080512269077553217234928
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 698188983512892486687768755666022601555562607333684852248
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 790333518395901894414476239448438099999456805466686029376
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 890565897970632827081016661836446524422879988130049114090
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 999323527492020342812526337080418410172306713152760045955
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 1117065038393671250660625134753524871442696443223028171327
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 1244272302333893776703415296118214106159318773413395152200
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 1381452557309192472917408123429182854391763428575391175745
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR36K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR36K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,36⟩
def factors := Factors.ofNum 5538 10716 6257

private def p36 : Recipe := ⟨0,65537,0xd1a4b0e08051c9f00d1508d8066a7d4c00d3a4b0e08051c9f00d3508d8066a7d4c00d5a4b0e08051c9f00d5508d8066a7d4c00d7a4b0e08051c9f00d7508d8066a7d4c00d9a4b0e08051c9f00d9508d8066a7d4c00dba4b0e08051c9f00d9014856b0e6bd3⟩
private def g36 := p36.grid factors row 36 Table.last
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) (Suffix.last factors row) ck36

private def p35 : Recipe := ⟨658,65538,0xd7dcd69c97abc2400d7de0e42b098b0900d7dee080f3e105f00d90905eb1956b4600d90e26936ec9e1200d9113442039710d00d728b586bd15a4f00d785ff0a9cef3e200d7bb3d02f778e3600db3c38a154f412e00d730f04c057353600db953db31aaf2e500d7852df78a8c1c800dbfa40da26406e000d7df74516d96feb00dd2dce55b34ce3200d91330c5b49aae400dd3f624275db48400d7db4c96ee10dca00db9f4c6486bfb7c00cf9eb87ae586ada00d7ded2f673a2a7e00d7e00a9c8c8f96300d7e0dcdacfd7eb800d90a3ee3f521f0800d90f5f8c4a951d300d9126d3adf624ce00d72b7434922f43e00d788bdb87208dd100d7bdfbb0cc9282500d9c41876421cbaa00d732181d3f553d300db21f1c7b69ee7700d786b750af8245900db6aa1ff5f3686e00d7e170ab498de4500dbb0d9c176c992000d91469be9065ea600dbc7a6305c1cf5200d7de0b44c32a7b800db11b39b02a4ded00cfc62f5e88b3262⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨819,65538,0xd7c1a61e3a7111600d7c4151325686e70000000000000000000d755126021f151c00d760606e544d3ad0000000000000000000d3245fbcbe38d3a00d3d9b9eabfdfb8700dd0bb12473d8ae800d7e3dc9509dccff00dd114e79567cbe900d7e8b58e32ade9d00dd0799e6c9a322d00d7c5cbfa0de5e6f00dbcaf22cff78acb00d767d3e1036579700db2f5bb6ad5614500d52ff8fd6847b8d00d3ca0da9a32322100cb730757a42fade0000000000000000000d7c5f805d66d76d00d7c86972b9b8b160000000000000000000d758f7c01e3f5da00d764511b807f2450000000000000000000d32de2f660df7c700d3e41a5c7d4ef5a00db8402f0dac651200d7e7e56728f634e00db8d0455bae099b00d7ed020b592d42e00db7fd710de1655400d7ca2215f2e359f00db4f4849a650d9b00d76bcbe850f69d900d9bb13a5cc8ebbd00d5356bd164ccdb500d33dfd3a2c25e0200cb494542c873082⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨419,72324,0xd5eda2400d9f0c6000000000000000000000000000000000000d51e89fdce55fe0000000000000000000000000000000000000cf9185704ac020800dbbcadcd7dd027300d77f505b76392bc00db86138d166239a00d749c3aeddf2fb900db3975eb5ca109600d5f1311a6ede6a400d9b395eba5f91d100d52aa44147e6e3a00d7a73f3e398539200d14b25046fa07cc00cfb6cdbad4b502200c7045ca71acd64d000000000000000000000000000000000000d5f570424f51dc8000000000000000000000000000000000000d5238c688beab5a000000000000000000000000000000000000cf98109421d51fe00db454f2b366f7c300d784a1a58ed759700db1e6ccf459f22300d74e96b0190995200d9cdf88a8e2631500d5f9072886c2b8300d942ad4c5dded1300d52fc230cd589ee00d73a8777d4e9a4000d14fcea8c04de3500cf3845ade17bf3700c5f965f80ada45b⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨540,79721,0xd962c06a67077c000d597a5e95b34df000d9198a7c7085aea00d539bb70a04388200d7901ffdfe9132500d397e59869274b400d5dee32e89c4ebb00d1923991523e53400d375f222dcefdcd00cd21534ee47787c00cb02605c1eae6ec00c18ecc04a2fd798⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨607,85534,0xcfff22a2418c0db00d106c8d9e947ad900d10b864247b0b0200cd5ee9def6e864000cd97ca686086cb600cdb832cd8ca1ce936c52427a6436238c00c7d3b74ef446cdc00c9436bb6c453fcf00d7990ea7a82f15400d34af7a6a7c80d000d72b3d6328665db00d1d4ad4b937359900d57fc011445082f00d10ec0f2084e8ca00d391130e90284b400cdccc365d813e9200cffe6e9565a8a4100c97a3be0972858500c72a3fb6963031d00bdbd9c2ad54cbfc00d1005ff7d45560e00d10797809cd707900d10c54e8fb400a100cd608ea51741f1200cd996f2e80e058900cdb9d793acfb5bd36c52fa81af33858500c7d765365314b7800c94542aa73baf1e00d72ebfe35eefed500d34bd07f99ebfe900d5bd7ca9d7790bd00d1d5ecf8d287d2000d51f13c559a226100d10f8f98bbdde6900d32eecaadc7a0d500cdce682bf86d76500cf89b97ba99915d00c97c12d4468f4d300c5c410bc1f23c6200bdc2c228227c713⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨684,89863,0xcd38f6b546da81f00cd41a07a3551bc10000000000000000000c9a955b77187f8d00c9eb68b69eb60100000000000000000000c1a79d31779653600c51788910f6922b00d51bb3b20ba55cc00cfc2215feb2c3a100d38a910eb43928700cf2e23377afcc7d00d1de9e09ab2431d00cd47a65ebbcc11700cfdf401bd971b2300cb0bb5fe4e6e25000cd39716819c2c0b00c5a8ab59d54004100c3569e378516c0400b9f008f88796b020000000000000000000cd3b024ec5d9c5a00cd43b0db134eb870000000000000000000c9ad0790b5619c500c9ef3c4bb2e71510000000000000000000c1b74ec0b6c7a0900c51b5e805bf8b9700d3a568a1364ea4800cfc4977e33b7eab00d326d2814a8ea9300cf2fdef21d8b31600d16739a200dc30500cd49ba01134279d00cf6a84a811a287d00cb0daa7cd5aeff800cbe03f80b9c751800c5acda1077b491600c305f8f0d8aadf100b9f570445dd4a46⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨727,92300,0xc9779a36ece0c42000000000000000000000000000000000000c7098e967e25b83000000000000000000000000000000000000bf4d4a8528db36400d16433733406b7c00cd178209f8c6d7800cfe27ecfbfab75b00cb6d3096689780e00cf1c9e91e246bfc00c97ff977d7b819f00cd15b86ef57a61100c72c185306f6c2400c95fb94b81f319300c17e830e16db3e000bf765d3d681dedf00b5bd40215a201ec000000000000000000000000000000000000c97b6ab3d9b127d000000000000000000000000000000000000c70ceb3a6f82a0c000000000000000000000000000000000000bf5990be9a0c3f700d1090d25b80d1d700cd19f1755f2ff9100cf693902970b88300cb7087977b0c7cb00cdabf05c56f4a4200c983d41a8c7a1ff00cba4992c6fa17b500c72f99222abae4500c90d6df1e4028ed00c1854a2b0a961eb00bf1fa5186bf552d00b5c59d82d6a558c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨791,93892,0xcd3b6ae3f1ce06100c94df2be6a6bdac00cba5e0d8573b57500c7ab6cab8f5f8b500c9e68187dedf6ea00c5b1f4c4b143d0900c7c8c9e11dc687200c3367c544eb04a600c506fe4cdcbd88d00bd065f38356f8b400bb0a4176fc3d38800b134cf90ec53949⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨601,95773,0xc1a29508318b0a600c1b1f02ac98fd3000c1bc0606357259500bdbfb830a21d8db00bf0bc3ac50ab75400bf24c7d4d543f9e36b53c7ede234a9c400b7bb58454dd2f4600b92ee4394ab22e000c9e5ec62c41ed8900c5777dcc7503fcb00c93b127ed59513c00c3d2825465ca11900c75b8ee02a88e8200c1c2e506b5ee86c00c52e8c40ddd0f0700bf34a7ae3a43cbf00c124d686fd58c1000b9609927abafc3600b727cb5b52c714000ad8f5cb391b3de600c1a95cdd68cb6fa00c1b8b80000d038600c1c2cddb6cb2bea00bdcae9dd5127abc00bf115c82a83084500bf2a60ab2cc908f36b5702c6026a535b00b7cbd622efc3aff00b93723281baa8bc00cd330db318f58df00c57c3ff05dcdb0c00cb8e2fb7dadc8ed00c3d8a92163162a200c9b73de8bcc155b00c1c9acdbed2eec100c77e5bb05a5476500bf3a408491c8db000c372163e495d92c00b968d8167ca821100b975d2b841f527e00ada74ed42c19cd4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨864,97449,0xbdb23726bff00a100bdc1c0d5762b34a0000000000000000000b9de7641f3816f600bb1e77308604e8d0000000000000000000b1c53644aea1e2300b50fa311778affd00c703448c7843a1500c18dc533ea4cdfb00c54a7ec52bf6de600bfe5741d610fbef00c366c0fb285bbd500bdcc98a36f12e4700c1396e1e8919f0c00bb3e0c4ad1ab42900bd51592885d1d1700b5950fd423b4af200b350cec281e5ae800a9cf31528a06e680000000000000000000bdc168c6717380900bdd11a9940b5bac0000000000000000000b9f7b1fbe886dc900bb2b87ec8ad7d5a0000000000000000036b3310cded7d19fc00b52889826a4250300c947a939a65d38700c1989dae88523cb00c7a1ad861f37d5b00bff3908ef56a85b00c5c56413695930700bddc0dc042fae9100c38c1c73073490800bb4b65eb7dbb51200bfaa56b57e5ed2d00b5af84331bf54fc00b5a9a7cd4139cd500ab1996ce504cb04⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨997,98098,0xb9ce7c081820b5f000000000000000000000000000000000000b71978a5e62fb86000000000000000000000000000000000000af5f5334da6f22c00c30d4848bbc502600bd9bf7e3c6eb29000c15588ce3e07d2000bbf4c286ad15d5100bf7269f5f46cc3200b9db7f6ff3b211a00bd46ebc5686546600b7478dc3e6855fe00b96dfd5e349e86000b177aa6a8613c3100af7113e5e47924b00a5aeaa553d04a76000000000000000000000000000000000000b9e92f6b5bff009000000000000000000000000000000000000b730ad32ec1ac82000000000000000000000000000000000000afd7ba360271a5500c55451422b8d52c00bdae84d9714d93500c3afa10ce5d4d2000bd069213026fd3000c1d420799e0f13e00b9f6800d21a73a900bf9d292753973d700b75fb91a014ec7c00bbce891c766ff7500b1ab19f7d2400c800b1d2702da16639800a71a1491d100969⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1238,98272,0xc15f2d5f78658df00b9c572325d7d65c00bfbc84050271e4400b914a2e95cb652700bde01e3b334cbeb00b708047fb2f8c4400bba18d9e1a3971400b363315bc7e4f9600b7bb64c5615c28a00ad66c2668d2e19600adaee89586bcf6600a1dd9827afc426e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨719,122900,0xb510e7bf6b38ed400b51c73678d13c0700b52408986703c4900afd4a70b5b152de00b1183bfa6b2155100b132645e076111a36a7238f223b4a45f00a993c43705f11d300ab14f5d2f0575ff00bf7409774b929dc00b9a10afacbc808800bd784fd9a0c8b9b00b792570c2ea395900bb408525251725400b529331d99f131400b7b456f2d472ff700b142fda7dc27c5900b35fc8551fe0d0f00ab42e8735044a0800a92d7c5d90f751d009f1af08b054ac71⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨283,119286,0xb10d358ad81d93a00b117ecafb259ac30000000000000000000abf1f97a10895aa00ad2a65bcfb1922d0000000000000000000a385730d298156c00a5de5444765467e00bb4f646f5e4e14c00b5768cdb9c9429300b95d714e24f2c2c00b374e7459801c6900b735191fc8c051b00b11f6b1246115b400b3bdf54c17f49e500ad4b6f0cfc9e33e00af9796fceaec5d500a769edd4f970c1d00a53eb87e44773fb009b3482e67247657⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨314,117095,0xad18fd917a4c413000000000000000000000000000000000000a921d12d72b5a7f000000000000000000000000000000000000a120bdb97e9aa4300b73fbbc64ef087400b1658abe502463800b553efb8ff5c46a00af6c29321acd69300b334fc6f5730c2f00ad217d0d04a5ade00afcc662f883754600a951f535beb3a1500abb5d247e3ae0a800a342b764a50325100a152e19989bcee30097124b985939077⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨350,116017,0xb33f72a1adfc6ca00ad63f9e466d6a9300b15685fe025227500ab6da44faa8635800af39351596dca5900a9233f1d54c059d00abcd87c8f6c1f6a00a540c48ecfe2d6e00a79b968b38e3d1d009da8f477c963587009d31a68364cf49b0091681c35e73c4f2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨310,116638,0xa505130ea3f102400a50f61690ba904400a51626348914e32009fbf534ad99315c00a10d05701289ceb00a126ddad9f7bc923695d581713eeca2800995ec5968b690f30099e251d422af0eb00af4528206a60b1d00a96681d0513ce7700ad59616b83c274200a76b8acd9abafd300ab352e70d053e8a00a51ac2bf2bfb0da00a7b298b1a4a1af300a137441b6ddc9ed00a35253957898b16009b1969fbecf537a0097eed5f08df8155008dd88312389c81c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨255,117611,0xa1043c9e2d712bc00a10e34ad0217dfb00000000000000000009bcf2d67c79af3c009d17c703668c2b40000000000000000000935237e921d08970095a3e891442017b00ab4504e7efba6f900a56272663dc73e200a956becb48aa14700a36516e9376dee700a732082e2a6687f00a1152b8fae41f8e00a3b65f65f50ce86009d3804bfd1ca9d5009f7ed12a529d36500973d3a2ac79ce36009520c37607cf384008b0bc8ed07fa69a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨286,117849,0x9d0d55151a5fe06000000000000000000000000000000000000990a11e4aa258c40000000000000000000000000000000000008ffea6f5c1549a100a7448ddedd1a10a00a15f7bb3a11eea500a5562f87bb403ac009f629b90feb013500a3332390e1209b3009d15647836c3d32009fbedfe03e4a2e700993872d6df6b361009b97d4cc964102900931d167bcdfb1b6009136d646ce223da0085e2a43dd7e376a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨322,117973,0xa347b264e0b5ad2009d60502768411aa00a1590e97acfcb3a009b62f9813d9de40009f34c6d9c943270009913e46c104b623009bbaa8ce4af908c00952535ba3b4b85800977e665556ce207008d7a75f6168391a008d19b71ffc220de00813e99dcd794870⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨281,119044,0x93e977f97c3850c0093fcfe7f56f5d2a009504e8b12fcd803008f98b422eb057fe008feba0869ef5f9100910d701616a2ca03685a9261bdb8fdc600893a17b49f978850089af3f70e145284009f4bd4548ac2b57009960a86420f2931009d59125da68523700975dd1a4941eb26009b2dbe6df95600f00950946ff1dc25e600979d63fe5e8f62000911c6dd1701455f00933a208ca7e71dc0089f6f2a1f1e70a60087c915e2a692955007da63854066f255⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨227,120053,0x8fe5b964d444ec3008ff87deb649c96600000000000000000008ba7290c5656620008bff3e1132c4c7e000000000000000000083345a33c73aea3008579a5f9fc27911009b48b86e7c0a845009559c321e3994f200995381bac4340c6009355064471a3a7e0097289c9d175c8d1009102cd761c0643b00939fa921602753a008d1d166d9e17d38008f6387cb86accf500871c854332faf6800850beb1172189d00079e1025a5899f82⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨258,120156,0x8bf5ce9d8697e0c00000000000000000000000000000000000087e6a4e68a456330000000000000000000000000000000000007fd28f30f85282a009745ca3234e4c47009154b3798e4fe78009550e34163fef65008f5112130f086ad0093287b0a86f2ee2008d02751d015456d008fa71be8f7a172400891db47ee94d1e0008b7b47a25abc0260083013da833eccb60081217f9ba99548b0075b4f683b1423a7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨292,120126,0x934748221b56916008d54331643c53b20091527a035eada22008b50a6a91b0320d008f2981264a12054008901031c3474fbe008ba339391ab89c800850ccbd618e09c5008764ddb0e54c22a007d5aa6eb4b8060e007d0835f946a326b007123e0036e65a27⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨246,121070,0x83c8f93212a5eeb0083db29a79de6d1a0083e71be249f5886007f794209de50943007fc546e190d4ed3007ff0976759a227b36758af906f073d3400792129a8908b3bb00798c78a84ff512e008f4a7d09b8b27c8008954034e46e2519008d51ff72d4d9c1800874bbb7eaa2a06e008b22cc6510083140083ef3f6f5c72412008788822d955c46900810609e42a111ef0083276ffa78465ae0079ce25233301b340077b1d22a6d498c2006d894917884e694⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨196,121949,0x7fc71c789a672e3007fd89e21d2c385700000000000000000007b890def3265623007bda027c8d5e6bd000000000000000003673210dbf1b144d400755d7642a0b93bb008b470bd33e4a1dd00854d75ff0b1c25f00894c9ee2276eb4e008343ef0b962e8a300871e5cd6ad8f2c0007fe4d970f0f934200838c0eeed0b5671007d081560d2d167f007f4fc7d3b1a7ea300770685d2e6130ae0075008a9a62b56120069c2068bb73cf31⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨229,121926,0x7bd82c2f586c57300000000000000000000000000000000000077c63019e6db3260000000000000000000000000000000000006fb6c8758581e4f0087445923b9c99c400814930b25be58af00854aa2392d1eca0007f41235d593a3de00831f15a230680d0007be64c121896fc0007f94ce4a58d887000790a271dc4fe6b2007b67b62ae3244d00071dddc1068a5dcb0071161856ea0bf3900659afe5123fbb10⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121794,0x83466f58cb2d8ee007d49a78f8fc00bd00814d154772c2e0c007b41f04b9566577007f21194eca9f45e0077e5d664b6df256007b92d9df42f01a00073f7df27ddf03c80077543342d5a6ee5006d46a0b84c8696c006bed185610b80f50061159c8ab59933d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122425,0x73b7ec54afe91f40073c861ca7500f5d0073d35da46ab8368006f726bd44ca650c006fb724b514e66d3006fddfe532ae4f810065b226ab293a3ea006928ba41804bebd00698703915e8fa2f007f482eeb24e62af00794ab4a4c3a825c007d4c0d968d9142e00773f46fd2482df4007b1b61d23dc78dd0073daa3bd02b27c700777c5a8514c9aba006ff668a974a50d400732088027f81a270069c2d08c0ae368c0067985199ab8a86e005d7fb63f6d31c9f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122757,0x6fbac6d353f149b006fcafce5ba1925a00000000000000000006b88c3d850220f5006bd3d831d3469b400000000000000000006330bc9d101a30700656ffd55ce9bee6007b41fdee668ac2100754416422577ac4007945968fe81ae44007339354170c3c36007717bf6c13413ce006fd62997c7917880073837a2803e03c5006d029d24ff0b7d8006f4d660be0c6d4f006709a6c38031b450063f0df49bbc61340059c7666d82dcc7d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,122138,0x6bc819ead4975bc00000000000000000000000000000000000067bcc2cea973a730000000000000000000000000000000000005f7bf92ad84ba6700773a4bd5003e71800713c86e235b960300753faeaf91cd84b006f344e4fed7ae73007315eb497e31323006bd52d138a0c062006f89648dd8c86560069032c3f328ff1f006b60f8d3d4ba2c20061d42bad2c7ba0c005f58dda459b85e8004f6ecba4ac14262⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121655,0x73322b573de9fcb006d3477fb3e57971007138466cc7ef14f006b2d32c8dbcd10c006f0f4ec7aeb51470067c778cefd6720e006b79cc2cd25fdc30063d545f6780bab90067393efaca94ef0005bc5386d90d16400055486d330537ed00047107d41137fd10⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122532,0x63752ede0d7904700638a3df86e521350063962a6e32d77b6005f0a9249c158b10005f5a83ed9a93d45005f81df8be3fdf7a00531aa16ba418f37005757107a74e75630057d56776e3369ce006f282cc56522f6400692977a03ddce36006d2a5cef8bc068a00671d8c7e2cd7a6c0069f6b80a7ad491500639e4a5096ff7f3006746eebccd9e31d005f9abcd631f390e0061b6f9e34e02bff0059100c3715f7712004b34fac9cca5d2800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124102,0x5f543bcef5450bc005f65f78c3ba7a66000000000000000000059e073f253c1020005b3c33f1c12d6aa00000000000000000004da9c753d982f6c005361c1dbbbb679e006b13d788d25e2ba00651384dbb1c6a910069121d296b7636100630486c3ede8cc90065c6c80fe44931b005f71b7517c86e7600632769fbf17bc21005b6b049206de267005db61e43fedb40000551894b8f4517d80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125083,0x5b3c1999666862900000000000000000000000000000000000055eee36ef63d2ae00000000000000000000000000000000000049b70cb387e8be30065f4d98b5538bea005ff28c69eda07af0063ee09c104ccc36005dd3f0298f4698e00619746e5d1ae96e005b493270e33d66e005f0933d94ac4c8d00573b2b75df1d4df00599cff9060dd41d004fa6e89f608d6460000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125776,0x61bff913abae316005bbcd64bed2093d005fb6f81f3906c3600599e436c29622f3005d65aac8297668f00571da5c4c2960660059c4cae0143b4ec0051e84a5d2fb9c5c005545324f088a3390047066fd688e4a9b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 12696674025120872242935850905921304585613166366757689896
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 15112216624413392328006988819351108379954871176344164084
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 17760387840052431576965138785671746460249657370149718490
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 20646453388360147693594210206515225353452515725770824368
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 23775703470196133707287253699958859823469893524322697475
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 27153452163572372738157018077581900370859374471488643718
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 30785036872843725762105706339605660277209098066703664019
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 34675817833719473670128063904301537280895127022923211012
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 38831177673343636064515641306936595997237408323291293691
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 43256521024694671721796216591059952458405104265801683734
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 47957274194558697885075311223813616164453955780916613488
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 52938884884334517035427565130756139222693340692950523496
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 58206821962933481111304093601508856360102580521291757506
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 63766575291042525913442063187106678900000216473598456851
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 69623655596024545275812861410483581694078345194145776176
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 75783594396736619105110300770277176628149579924751534162
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 82251943977553436146977812655393487482246658932207745842
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 89034277410890536803993721350292014249526693176161416618
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR36K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

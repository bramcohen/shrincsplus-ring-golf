import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,28⟩
def factors := Factors.ofNum 5022 8796 5623

private def p28 : Recipe := ⟨0,65537,0xd15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨290,65538,0xd79b8711a2c0f3b00d79cbfe251e142700d79d8d5505cc99100d7d32c75024a0a700d7dcf089ccdcc0f00d7e2810cea5c2fb00d72e983225b45c800d77d5fdc72d55a800d7a821e25ba29b700db0bf3be0e3f95300d702a80bb6730c200db596f208ac2f2d00d74c530326c46a500dbb3daa6ca7e94700d79e194d710154500dd088dc6aee99f900d7e608feaabbc3e00dd235df66d3d11b00d7c24cf10207b8c00dbadd6a16565f1400d13da104a85d59000d79c2f3041e67ba00d79d6800f106ca600d79e3573a4f221000d7d3fc7cbe3fb2b00d7ddc09188d269400d7e35114a651d7f00d72f87f3baafc7b00d77e4f9e07d0c5c00d7a911a3f09e06a00d93a5e10faadb9600d7030b6679c8bed00d99592af5aa2bdd00d74cd5bd5ecea1d00db0016c4222a82800d79ec16c1026dc400db3712ce16a4f3400d7e6d90666b16c300db54ae07005771900d7c33cb2970324100d9d27142e15f87b00d14505e4666ab1d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨415,65538,0xd7a307f0d98478900d7a586d567794870000000000000000000d748a87ed228f3600d753a6750d494260000000000000000000d364a014b2008c000d505eea5225ef2c00dbe2119132acbb100d7b500677b3803800dbf218c8e7b8f6d00d7bf2bf882baa2d00dbe86d018faf9e100d7a73b6aacaabf300dbb405795e85a0900d75ab700abb1ea500db2eece9f98eddd00d541fff4f18c85900d577ccfa883711200cd7ac81a6e59c690000000000000000000d7a448f59c62e8d00d7a6c8d2fb4c9170000000000000000000d7496316196e71000d7546537b6f928a0000000000000000000d362196fdebcef700d504d03f640eb7d00db1e969858cfef200d7b65e377ab97da00db28b4073ab96c300d7c091f3583755e00db238f744d22ada00d7a87e11c4cd57e00db05105f1c8ffc800d75b7868a84c2bc00d96a74b1b843fad00d540f8284ff75c100d3ad138cf7a265800cd215dd09a8edd1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨276,71518,0xd5f11a668e2f6fa000000000000000000000000000000000000d52f061f2d9c57c000000000000000000000000000000000000d11dab4e516b3b800dbac737afd86fe400d772cf8bb131c3400db7d41f445ccfed00d7441d357dc33f800db38bf2d17c73e400d5f4e65362536ee00d9c17d6208a373500d53b5469a33f26f00d7d6ef54975974200d19da0f17889aea00d1bc60f49f8a36b00c92e8877dabe958000000000000000000000000000000000000d5f1036db8e6f74000000000000000000000000000000000000d52cb705be6c236000000000000000000000000000000000000d10b33ffd82e8dc00db011263d587fa500d7740c1090cad3c00d9cb15ec1fdd56300d744db7049c74d700d979c6cccd6c41900d5f4d213582852a00d910b7269964d6800d5390b8e681bfd100d71e3baf5d6242800d18b1659422e73b00d101b21572e173800c7fc692befd5b64⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨385,78699,0xd92b3ef17d4d02d00d59d4c6c996508200d7e3ceaaaeb471700d5439b1a6a15c6200d7617206dfaf6a200d3b0787c6567ab100d5bb6fd2de77ac600d1c28024692465900d3813f1b7f2e57300cd9617c9006354f00cbdf8ea995ff18300c3d3f2218cefbea⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨433,84196,0xd127c2c682bbe2900d12f699d59c082c00d134701fcd0257a00cdc226c8e73b38000cf00ed734d271e200cf1313857ac190e56c70cd27069e594f00c965926e01b3de900c9e347ead859f8e00d7b8230ee913afb00d36641be399af7a00d7483fe9b80294000d30358723ddc06d00d5b1e00b4eb1fa000d137dc9d54e1be300d3dd8f6c192287300cf1e97c0600cf6f00d1570f14c9144e500cb181ba0b8ca85600c94337fe04baf6400c102dc2c064e4a200d12815a11f7ca2000d12fbc77f68142400d134c2fa69c317300cdc2d7895a3f30300cf0145d386a91a300cf136be5b4438ce56c70f8efe5ab40c100c9667a1e05bf69100c9e42f9adc6583600d70b15fe4f1963800d36696c6239ab0d00d5907bfec0d6b5900d303976a754bac000d509d5d3dc4d48d00d1382f77f1a27da00d326f1c52b2e8b200cf1ef020998ef3000cfade5ec930e13900cb188f78bad04a900c7879d130a4575b00c104684ae36029e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨498,88052,0xcd8d604d020f90600cd97227980b70570000000000000000000cb2d257d71f278200cb54703bdb7a5060000000000000000000c3aa1d99e68ecc400c5ce59e2a92e44e00d5491c6f15828dd00d107323d7a0525e00d3d51f7403ded0c00cf6b7501e88ca5000d3275a319e28bee00cd9de944e3aab3f00d13925519b0d67a00cb6e89fc91058fe00cdc5c746338486000c74fcba928fee5800c582a38671c21cf00bd2bbcd5f84c5f30000000000000000000cd8e16b8dc00ee100cd97dacfd914cca0000000000000000000cb2d995dd13b45200cb54eb3206440c60000000000000000000c3a5d3767b1e2b500c5ce04fc9ea20c200d390af3dd23ddef00d107afe3df61c8c00d31f251e2578a3a00cf6c1f9e60a0b3100d16af51c8b2cab300cd9ea2e96798b2700cf83564a2e166c900cb6f0971b3ee89400cd1b25bbe13842900c74fb70c901a17a00c3e386eaf2a42c900bd1ac2216779c85⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨539,90187,0xcb044093a5f210a000000000000000000000000000000000000c795497cd46b4ee000000000000000000000000000000000000c160261b92bb2c300d1c1984381eac0a00cd641ac09e0055500d138e6a33f8adaa00cbdfd8f7903be5f00cf7feb3ce7ac3d300cb0952204380e1900cd8bed4c2a5310100c7c0d125fd9c6d200cb1273a0112976300c350cabfd4a62b300c1bf1dd9cbbb3ce00b934be45ad0016a000000000000000000000000000000000000cb04b52d066a383000000000000000000000000000000000000c79566129af17e6000000000000000000000000000000000000c159dd13728080d00d11225c660680c200cd64fd6b9f909e900cf7fb7a1ea4374000cbe0ed7ebb7f37f00cdd88c00dcab3d700cb09c88af023f0300cbea6c5abc3873700c7c0f8b71a2f80100c956f1149eb9e9200c34e78567071c1e00c1197de9dd19d5100b9173a34cf6c8c6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨571,91726,0xcd63a32fb0eeb0f00c9cb67a84b14d8400cbe89cd9c73bca700c92ed634ee7ae4f00cb24d3b4c3f15ee00c742958942e4ffb00c92281f8e87f64200c3f4e5aefea056f00c570c0e5e7ec0b200bf113db706bc35a00bd26b62e79a6c4d00b3de4fe7898612e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨448,93622,0xc3552d7df12a63100c36097ba1b76e2300c36816f7a4e96a500bf975bc0e89a8a900bfde303a4991a3f00c10345ee99dc54056b795a962baa3e1500b9f0b89d7746e0100bb4cf1bcb4ed9bc00cb6776bbe21fab400c7186139487ede100c9deab7b26d863300c5670cb8f029e6400c9128ec01dcca2300c36d3288711cd7200c5fb819da1fd0de00c11013f99b10db500c31807e2bbe09bb00bb80b5d0f610c1200b9a659632dba0d400b141e671cef894300c35c56b6d367c1800c367c0f2fdb440900c36f40308726c8b00bfa3dddf6c65d2d00bfeab258cd5cec400c10986fddbc1f8356b7d9036020b30a600bb039af4ab4837800bb583062a49263400cdaa77e5b7ae02900c71d361986c4dee00cd1bf28101bf04800c56d60179dc684400cb45bc4bfd5a9f300c3745bc1535a35800c92d0d975e0378900c1165508dcf67f700c54c3a9b0755e1d00bb8bf476e5b588b00bbf5135ca26813700b15f1084ad2ca50⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨804,95165,0xbf835e291c79b2f00bf8f9cb9df8959d0000000000000000000bbe43d885f2644800bd1a12ddf9114b20000000000000000000b53caeee3829d3c00b747ac74382430b00c7a0bd22428410700c342dad1c2bb5e800c711292e0c32ebd00c196f0ac290874400c5354384fad0cdc00bf98253969a86c800c31fec27bcb767800bd34b9848ba687d00bf5d9f915b26c8100b7d5ecf8a3b1b5600b7083b5c711f47d00ad845983532e6020000000000000000000bf95098a954a2bc00bfa1727ffc6175b0000000000000000000bd0219e56ae791d00bd2a8e5ac7a6cc80000000000000000000b58fd598f681cd400b76d765413ae6fc00c9ee6b637d5a1e700c34eaa7996ae9b900c9441413198909a00c1a6a4a847ccd8900c76ee932ec7169800bfaa17e15b5a93800c5559774c4ecb7500bd458674dc5159800c19ecb27bb5c6a900b7fdd57f269373c00b9397c2d145554700aded3525cacd6f9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨898,95618,0xbbc3a9be40edbac000000000000000000000000000000000000b9353fa3932ec28000000000000000000000000000000000000b303ef2488231ab00c3d84398796c87000bf6d23d382e7da300c334a5e3a9a748700bdcb777f1e3bf7f00c15e03e51e04b8400bbcea14733fefe400bf4970c979616c900b95e4028209c28c00bb9ab7b8e44c05700b3e0d617fa1f39500b334c1b27a3c3d400a98f184178b6fce000000000000000000000000000000000000bbe602b7b903e08000000000000000000000000000000000000b955d5437c10bc6000000000000000000000000000000000000b353ad7f524754e00c71825b906a75d000bf831fe5ba9d99600c56e2e2fb16eeef00bde938345d59cad00c39f422efb3529800bbf1525bb5f12d300c186d94787798d900b98002109ff4cfc00bde746a7e31a11000b51a127f3deb3e200b56e4f2d76f527b00ab135b1cdeb6403⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1038,95669,0xc33cb91375557cf00bbc2004b04cd93400c19da347a92cd5b00bb1cf8b2c77b2d800bfd39bf1d04d6f200b921ad09b9e602600bdb20e7efee862c00b5b2870462bd6d400bb0126ff94562a400b113ef4f26d501100b1777c554cf2b3e00a70db851453ba1c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨579,111404,0xb702b94b0f5be6c00b70c2b90427271500b7125fd07507a7600b30ec6770bc325900b33cf581529946500b357461cb54a32456ab12de89155f7f600ad33f54f3f8fb8900ad9cafbff8ff35700bfeb3361311ab3b00bb2fe254e0ede1e00bf1365098e6f2f300b9472b30550256b00bd096370758247000b71699e0ff8c0de00b9a279452b8a5c300b367f8ebde7a0ce00b59fd69a18e79bc00addcc7f666e21e400ad3185dab84892b00a3633a883e0f5b3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,109451,0xb3204f4a7a3af8200b329e579567a2250000000000000000000af442e647e6d47600af78b28b1e471030000000000000000000a78c87baa176d4900a98b94d77e2f4c300bd0187940081b6c00b73ca88701263b900bb25fe6be0eb7ad00b55b9e380a2f96c00b9226e29c45a15900b33095fdfa940fc00b5ddfa7384949f500af9bb704622a96800b306b42986ffb3100ab1de5fcdf8edf200a96534a790d5c96009f9007ca8d45554⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨311,108170,0xaf4fecf7fb65a17000000000000000000000000000000000000ab9d699a8776e86000000000000000000000000000000000000a535770673bfa4200b91952ca18b738700b359459f5df64b400b7456e456c92c5b00b180c7f11db183800b5476cdcd0e3c2f00af5846b35ea291300b3132d54b15a09f00abd39bcea3a4ae400af3415481451cf400a71cbbc97d72ad700a5958e5ad2f89f6009b968cc792236e4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨382,107680,0xb53e12a0654e87a00af843851ceb553d00b37136a69e0b7aa00adb1e9fc9ea606200b17365ba611b4fe00ab82830077c6a0700af330e8844f0d3200a7f241037fe022600ab42b293a19426e00a1ded2b5b08a24100a193ef64de81a36009763b57d9f093ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,108570,0xa7873e44784156a00a794eb9c9e9fc9000a79de731d1d6fdd00a3934c754c40f7000a3d9c13f3b78b9500a500f32e7d0d99b569b629bc18cde141009daea5a0d42065c009f216f5e2fa1ff600b16be16e24cbb2400abb693fa9339e6600afa172671cada2500a9e304da8ed85a900ad9ae688bf52b4600a7a405e28ddc16200ab4651f550a579100a50dafed222673500a739a277222b27c009f4ecaba8e99796009d9e526b1dd02220093cd7adfb8f6cd3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,109517,0xa3b5a85acc4a37f00a3c3ec3b19a043a00000000000000000009fdc66fcd2ef0aa00a115de04fc12bde0000000000000000000991328ba594a2dd009b174377268406000ad971a68402dfc600a7e54dd8163b10900abcfa9ea6f1a6ec00a70992d33c2f94400a9c799f70c7807b00a3cddede30e859500a770f5d1846b1dc00a130543a8b4182000a3872dada82dd13009b9378e657787ac0099fea611395ff2f0091148905a279574⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,109656,0x9ffb124976ffc740000000000000000000000000000000000009d2e33423aa28de00000000000000000000000000000000000095b6b092295516b00a9c83976b1572fc00a50e06aebc897c500a903f8986d699ad00a328371f4e1699d00a700f63562882aa00a103d11361a235b00a3a5d2262f81924009d56cbe9e15407f009fc9d5210d3f50f009795237a28944c7009729e7e36bab85d008d1ecbe25de72f0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109757,0xa702e1550f74eaf00a130342e36b18c200a5269df04d85516009f4d253a9ae02a500a3220e20f6e5118009d220eb6ef121f6009fd45888d81874000996c356c20b0385009be05d5a05cfcac00935684b30cf7da10093268607a1f99380087d7d85957ee1bf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110500,0x9927adf957793370099318184a228b90009938104409aefe700953193f7861b7850095634074afac0b500957f55598af84d5008d112176cbae5d0008f4de920760f3fd008fb0c8b9fea352000a3238a3a23e87cf009d55a1c4a5a59fc00a1488ce9209141d009b7173a229a4142009f3de116c45085200993c67fc2cf69e6009bf05cb6ab96577009590fb3859a0d9d0097d88f2eab28206008fef7e7e0a583ee008f1d0fbfc052d01008550fcefd863ea1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110886,0x954b9f3e1426be70095560a0d36e44a60000000000000000000916cafa69fa822f0091a5d716c8ec941000000000000000000089a66507d44d9cb008bbbcdb042e6315009f3f66d263a0c31009975ba6a94e1345009d6770b6cff288c009794354e92a1c58009b5dbd4a4aad99800955d3331d402aac00991903afb1c07f30091cb59366c5311300952a3dd29aa602a008d3597359ccfd5c008b72af12281de4e0081a602bb26913f6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110348,0x9177648fe317e2e0000000000000000000000000000000000008dbeaa405b97e640000000000000000000000000000000000008717af70a4deb54009b592d93b18f7a3009594153b54678eb009986813cacda4730093b81a81a50fde000977fca12210135b0091807df8741ff23009539882b3ed1044008df9d470f8419f90091531f9b358d1430089262195982690a00871f528d8ab7a400079111f91e5695e4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110063,0x977033a73bc20660091aefd947e39af20095a0e987005a0f3008fd570734ccccd7009397e895cd46cc4008d956d7ea4ed6cc009145ad29478f7c50089f0f90f010e017008d40ce2f0f54157008353d04bba4aba9007da2c05c119380f0071184da41415721⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111144,0x896863a99f76c5500897b226d6c0ae77008985bf80ef2bd9400853235cd004c461008586df7515f8c870085b08dce0bf76010079adf6c8ed94666007f01fd4c553a9af007f60b7486e79b83009383627d6a34178008dc38c7f5d4d4ab0091afdd31f99844b008be1dc8968488d2008f98155aed1fc1200898cfadd4083402008d2f29161416a6e0085cae2d0fe13d2b0087ebeceee380bd1007f98b7b7ea5408c007515568d0966a6400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112934,0x855defb8cce378e00856e7526658a3d200000000000000000008129370eb0bfa6400817baccac1826df00000000000000000007543ddfb4feba92007b0a07d92031e39008f848fb4c3bae410089c1d724c595bc1008da9ba30453338d0087d6e8b91f6a97b008b8a2d5f97cd7080085796ae06a35fc2008922a49cf7b5f480081ae84188d39fad008500f583bba1ab9007ba5a9f0139fdae0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114086,0x8157f8e3e26741a0000000000000000000000000000000000007d407dc67adbd6f000000000000000000000000000000000000714df62ed36f73f008b78e3dac0e5f4f0085b26d4c62f3e2d008998ea29a8cb72f0083c24309aa6074900877727d5e47c606008164c29b4bb08f7008513ff8cf9fd2d1007d8bec7ee5430d2007ff4ecb5ecd416200773e0896439af400000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114922,0x876643dee36123900819ba863a3b0959008581524c0e575a2007fa647ef48939c300835c2a8379db6b5007d468f32e154992007fee8807269330c00794357214713950007b92b7679457906006d8f3e553bd54080000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 151454538913282843252923796534781915856275743135954077138145328

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
